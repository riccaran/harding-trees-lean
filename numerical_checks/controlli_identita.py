import random, sys
from math import comb
sys.setrecursionlimit(10000)
random.seed(7)
exec(open('controlli.py', encoding='utf-8').read().split('esiti = {}')[0])  # solo taglio()
esiti = {}
R = 14
def rnd(): 
    v = [random.randint(-9, 9) for _ in range(3*R)]
    return lambda x: v[x]
# (a) decomposizione di M(If,Ig) (p3_lemma_33696123)
ok = True
for _ in range(30):
    f, g = rnd(), rnd()
    I = lambda h: (lambda x: sum(h(i) for i in range(x)))
    M = lambda p, q: (lambda x, y: p(x) * q(x + y))
    Mfg, Mgf = M(f, g), M(g, f)
    V = lambda x, y: Mfg(x, y) + Mgf(x, y)
    Gam = lambda F: (lambda x, y: sum(F(i, x - i + y) for i in range(x)))
    S1rho = lambda F: (lambda x, y: sum(F(i, 0) for i in range(x)))
    S2 = lambda F: (lambda x, y: sum(F(x, i) for i in range(y)))
    for x in range(R):
        for y in range(R):
            lhs = M(I(f), I(g))(x, y)
            rhs = S1rho(Mfg)(x, y) + S1rho(Gam(V))(x, y) + S2(Gam(Mfg))(x, y)
            if lhs != rhs: ok = False
esiti['decomposizione di M(If,Ig) su funzioni casuali'] = ok
# (b) identita' del prodotto (p3_lemma_0e36e440)
ok = True
for _ in range(30):
    A, B, a, b, Cf, Df = (rnd() for _ in range(6))
    M = lambda p, q: (lambda x, y: p(x) * q(x + y))
    mul = lambda p, q: (lambda x: p(x) * q(x))
    for x in range(R):
        for y in range(R):
            d1 = M(mul(Cf, A), mul(Df, B))(x, y) - M(mul(Cf, a), mul(Df, b))(x, y)
            if d1 != M(Cf, Df)(x, y) * (M(A, B)(x, y) - M(a, b)(x, y)): ok = False
            sym = d1 + M(mul(Df, B), mul(Cf, A))(x, y) - M(mul(Df, b), mul(Cf, a))(x, y)
            rhs = (M(Cf, Df)(x, y) - M(Df, Cf)(x, y)) * (M(A, B)(x, y) - M(a, b)(x, y)) + M(Df, Cf)(x, y) * ((M(A, B)(x, y) - M(a, b)(x, y)) + (M(B, A)(x, y) - M(b, a)(x, y)))
            if sym != rhs: ok = False
esiti['identita del prodotto per M su funzioni casuali'] = ok
# (c) identita' di F e di somma parziale nel lemma di Harding (p3_lemma_fb8810f8)
ok = True
for _ in range(30):
    la, ra, lb, rb = rnd(), rnd(), rnd(), rnd()
    Fa = lambda i: la(i) * ra(i); Fb = lambda i: lb(i) * rb(i)
    Oa = lambda m: sum(Fa(j) for j in range(m)); Ob = lambda m: sum(Fb(j) for j in range(m))
    for m in range(R):
        for d in range(R):
            X = la(m) * lb(m + d) - lb(m) * la(m + d); Y = ra(m) * rb(m + d) - rb(m) * ra(m + d)
            if Fa(m) * Fb(m + d) - Fb(m) * Fa(m + d) != X * ra(m) * rb(m + d) + Y * lb(m) * la(m + d): ok = False
            phi = lambda j, e: Fa(j) * Fb(j + e) - Fb(j) * Fa(j + e)
            if Oa(m) * Ob(m + d) - Ob(m) * Oa(m + d) != sum(sum(phi(j, m - j + i) for j in range(m)) for i in range(d)): ok = False
esiti['identita di F e somma parziale (lemma di Harding)'] = ok
# (d) rotazione: O((C,A),B) - O((C,a),b) = sum_{j<x} sum_{i<j} O_C(i) Delta(i, j-i), su funzioni casuali
ok = True
for _ in range(30):
    Oc, OA, OB, Oa_, Ob_ = (rnd() for _ in range(5))
    I = lambda h: (lambda x: sum(h(i) for i in range(x)))
    node = lambda p, q: I(lambda i: p(i) * q(i))
    Delta = lambda i, e: OA(i) * OB(i + e) - Oa_(i) * Ob_(i + e)
    for x in range(R):
        lhs = node(node(Oc, OA), OB)(x) - node(node(Oc, Oa_), Ob_)(x)
        rhs = sum(sum(Oc(i) * Delta(i, j - i) for i in range(j)) for j in range(x))
        if lhs != rhs: ok = False
esiti['identita della rotazione su funzioni casuali'] = ok
# (e) aritmetica del taglio: alternativa per tau(n+1) (92267a0a, edef0d9d) e decomposizione diadica (cb78914f)
ok = True
for n in range(4, 1_000_000):
    t, t1 = taglio(n), taglio(n + 1)
    if not (t1 == t or (n == 3 * t and t1 == 2 * t)): ok = False; break
    if n % 3 != 0 and t1 != t: ok = False; break
esiti['tau(n+1)=tau(n) oppure n=3tau(n) e tau(n+1)=2tau(n), 4<=n<10^6'] = ok
ok = True
for k in range(0, 17):
    for n in range(2 * 2**k, 4 * 2**k + 1):
        t = taglio(n); x, y = sorted((t, n - t))
        if not (2**k <= x <= y <= 2 * 2**k): ok = False
esiti['decomposizione diadica per k<=16'] = ok
for k, v in esiti.items(): print(('OK   ' if v else 'FALSO'), k)
