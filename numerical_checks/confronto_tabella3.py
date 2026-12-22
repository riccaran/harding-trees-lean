# Conta le storie con eventi simultanei direttamente dalla definizione (forza bruta) e con la ricorrenza.
import itertools, sys
from math import comb
from functools import lru_cache

def forme(n):
    # forme binarie radicate NON ordinate con n foglie, come tuple canoniche
    if n == 1: return ['L']
    out = set()
    for a in range(1, n // 2 + 1):
        for A in forme(a):
            for B in forme(n - a):
                out.add(tuple(sorted((A, B), key=repr)))
    return sorted(out, key=repr)

def interni(T, path=()):
    if T == 'L': return []
    A, B = T
    return [path] + interni(A, path + (0,)) + interni(B, path + (1,))

def storie_bruta(T, z):
    nodi = interni(T); k = len(nodi)
    if k == 0: return 1 if z == 0 else 0
    coppie = [(i, j) for i, p in enumerate(nodi) for j, q in enumerate(nodi) if i != j and q[:len(p)] == p]
    c = 0
    for f in itertools.product(range(z), repeat=k):
        if len(set(f)) == z and all(f[i] < f[j] for i, j in coppie): c += 1
    return c

def fusione(f, g, z):  # numero di modi: coppie di sottoinsiemi di {0..z-1} di taglie i,j che coprono
    return sum(comb(z, i) * comb(i, i + j - z) * f[i] * g[j] for i in range(len(f)) for j in range(len(g)) if 0 <= i + j - z <= i)

@lru_cache(None)
def profilo(T, zmax):
    if T == 'L': return tuple([1] + [0] * zmax)
    A, B = T
    pa, pb = profilo(A, zmax), profilo(B, zmax)
    return tuple([0] + [fusione(pa, pb, z) for z in range(zmax)])

def taglio(n):
    if n < 4: return 1
    q = (n - 1) // 3
    return 2 ** (q.bit_length())

def harding(n):
    if n <= 1: return 'L'
    a = taglio(n)
    return tuple(sorted((harding(a), harding(n - a)), key=repr))

# 1) la ricorrenza coincide con la forza bruta per n <= 7
for n in range(1, 8):
    for T in forme(n):
        p = profilo(T, n)
        for z in range(n + 1):
            assert storie_bruta(T, z) == p[z], (n, T, z)
print('forza bruta = ricorrenza per n<=7: ok')
# 2) massimi per n <= 12 e confronto con h_n
massimi = {}
for n in range(2, 13):
    zmax = n
    tutte = [profilo(T, zmax) for T in forme(n)]
    h = profilo(harding(n), zmax)
    lo = (n - 1).bit_length()  # ceil(log2 n)
    riga = []
    for z in range(lo, n):
        m = max(p[z] for p in tutte); quante = sum(1 for p in tutte if p[z] == m)
        assert h[z] == m
        riga.append(f'z={z}:{m}' + (f'(x{quante})' if quante > 1 else ''))
        massimi.setdefault(n, []).append(m)
    print(f'n={n} forme={len(tutte)} ' + ' '.join(riga))

# 3) confronto con la Tabella 3 di Dickey e Rosenberg, Discrete Applied Mathematics 391 (2026)
#    192-203: valori per 2 <= n <= 12 e ceil(log2 n) <= z <= n-1, in ordine crescente di z
TABELLA3 = {
    2: [1], 3: [1], 4: [1, 2], 5: [2, 3], 6: [2, 9, 8], 7: [1, 12, 30, 20],
    8: [1, 22, 102, 160, 80], 9: [10, 114, 380, 485, 210],
    10: [10, 198, 1100, 2495, 2478, 896],
    11: [5, 204, 1930, 7260, 12810, 10640, 3360],
    12: [5, 344, 4890, 27110, 72702, 101024, 70080, 19200],
}
uguali = sum(1 for n in TABELLA3 for a, b in zip(TABELLA3[n], massimi[n]) if a == b)
totale = sum(len(v) for v in TABELLA3.values())
assert all(len(TABELLA3[n]) == len(massimi[n]) for n in TABELLA3) and uguali == totale
print(f'Tabella 3: {uguali} valori su {totale} coincidono')
