# Controlli numerici esatti (interi) dei fatti usati nella dimostrazione leggibile.
import sys
from math import comb
from functools import lru_cache

def taglio(n):
    if n < 4: return 1
    q = (n - 1) // 3
    return 2 ** (q.bit_length() - 1 + 1)   # 2^(floor(log2 q)+1)

esiti = {}
# 1. taglio(n) e' l'unica potenza di 2 in [n/3, 2n/3)
ok = True
for n in range(2, 1_000_001):
    t = taglio(n)
    if not (3 * t >= n and 3 * t < 2 * n and t & (t - 1) == 0): ok = False; print('caratterizzazione falsa', n); break
esiti['taglio = potenza di 2 in [n/3,2n/3), n<=10^6'] = ok
# 2. monotonia di min e max della divisione (p3_lemma_553a2be8)
ok = True
for n in range(2, 1_000_000):
    a, b = taglio(n), n - taglio(n); c, d = taglio(n+1), n + 1 - taglio(n+1)
    if not (min(a,b) <= min(c,d) and max(a,b) <= max(c,d)): ok = False; print('monotonia falsa', n); break
esiti['min e max della divisione crescono con n, n<10^6'] = ok
# 3. tricotomia (p3_lemma_90c67e91)
ok = True
for a in range(1, 600):
    for b in range(a, 600):
        c1 = a == taglio(a+b) or b == taglio(a+b)
        c2 = any(2**k < a and b < 2**(k+1) for k in range(12))
        c3 = any(a < 2**k < b for k in range(12))
        if not (c1 or c2 or c3): ok = False; print('tricotomia falsa', a, b)
esiti['tricotomia per 1<=a<=b<600'] = ok

# Storie: s_T(z) con la ricorrenza; O_T(x) strutturale
def fusione(f, g, z):
    tot = 0
    for a in range(z+1):
        for b in range(z+1):
            if z <= a + b:
                tot += f(a) * g(b) * comb(z, a) * comb(a, a + b - z)
    return tot

class Albero:
    def __init__(self, sx=None, dx=None):
        self.sx, self.dx = sx, dx
        self.foglie = 1 if sx is None else sx.foglie + dx.foglie
        self._s = {}
    def s(self, z):
        if z in self._s: return self._s[z]
        if self.sx is None: v = 1 if z == 0 else 0
        elif z == 0: v = 0
        else: v = fusione(self.sx.s, self.dx.s, z - 1)
        self._s[z] = v; return v
    def O(self, x):
        if self.sx is None: return 1
        return sum(self.sx.O(i) * self.dx.O(i) for i in range(x))

@lru_cache(None)
def harding(n):
    if n <= 1: return Albero()
    t = taglio(n)
    return Albero(harding(t), harding(n - t))

# 4. O_T(x) = sum_z C(x,z) s_T(z) (trasformata binomiale) su alberi di Harding e tagli
ok = True
for n in range(1, 16):
    for i in range(1, n):
        T = Albero(harding(i), harding(n - i))
        for x in range(0, 14):
            if T.O(x) != sum(comb(x, z) * T.s(z) for z in range(x + 1)): ok = False
esiti['O_T = trasformata binomiale di s_T (tagli con n<16)'] = ok
# 5. disuguaglianza dei tagli per n <= 45
ok = True
for n in range(2, 46):
    h = harding(n)
    for i in range(1, n):
        T = Albero(harding(i), harding(n - i))
        for z in range(n):
            if T.s(z) > h.s(z): ok = False; print('taglio falso', n, i, z)
esiti['disuguaglianza dei tagli, n<=45'] = ok

# 6. cuore: W_{a,b}(m,d) = O_a(m) O_b(m+d) - O_b(m) O_a(m+d) ha coefficienti >= 0 nella base C(m,p) C(d,q)
def diff_tab(vals):
    # vals[m][d] su griglia; restituisce coefficienti D^p E^q f(0,0)
    import copy
    rows = [list(r) for r in vals]
    # differenze in d per ogni riga
    for r in range(len(rows)):
        row = rows[r]; coeffs = []
        cur = row[:]
        while cur:
            coeffs.append(cur[0]); cur = [cur[k+1] - cur[k] for k in range(len(cur) - 1)]
        rows[r] = coeffs
    # differenze in m per ogni colonna
    ncol = len(rows[0]); out = [[0]*ncol for _ in rows]
    for q in range(ncol):
        cur = [rows[m][q] for m in range(len(rows))]; p = 0
        while cur:
            out[p][q] = cur[0]; cur = [cur[k+1] - cur[k] for k in range(len(cur) - 1)]; p += 1
    return out
LIM = int(sys.argv[1]) if len(sys.argv) > 1 else 22
ok = True; minimo_pos = None; coppie = 0
Ocache = {}
def Oh(n, x):
    key = (n, x)
    if key not in Ocache: Ocache[key] = harding(n).O(x)
    return Ocache[key]
for b in range(1, LIM + 1):
    for a in range(1, b + 1):
        Mm = (a - 1) + (b - 1) + 1; Md = (b - 1) + 1
        vals = [[Oh(a, m) * Oh(b, m + d) - Oh(b, m) * Oh(a, m + d) for d in range(Md + 1)] for m in range(Mm + 1)]
        c = diff_tab(vals)
        if min(min(r) for r in c) < 0: ok = False; print('Q falsa per', a, b)
        coppie += 1
esiti[f'scambio di Harding in Q per 1<=a<=b<={LIM} ({coppie} coppie)'] = ok
# 7. controprova: per alberi qualunque lo scambio NON e' sempre in Q (serve la struttura di Harding)
import itertools
def tutti(n):
    if n == 1: return [Albero()]
    res = []
    for i in range(1, n):
        for A in tutti(i):
            for B in tutti(n - i):
                res.append(Albero(A, B))
    return res
for k, v in esiti.items(): print(('OK   ' if v else 'FALSO'), k)
