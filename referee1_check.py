# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "mpmath"]
# ///
"""Referee checks for work/0042/proof.md (constants, identities, lemmas, small N)."""
import math, random, sys
from fractions import Fraction as Fr
from itertools import combinations
import numpy as np
from mpmath import mp, mpf, log, floor, sqrt
random.seed(42)

# ---- 1. constant chains, exact, at the least p allowed by (1.3) --------------
for l in range(1, 61):
    th = Fr(1, 10**4*l*l); K = 10**4*l**3; q = (th/2)**l
    # least integer s with q^2 s >= 32 l^2 K ; take p ~ s^2 (primality is irrelevant here)
    s = math.ceil(Fr(32*l*l*K)/(q*q)); p = s*s
    assert p >= 10**4 and 10*l < p
    amax = s  # a < sqrt p
    Q1 = q*p/(4*l); Q2 = K*amax
    assert Q1/2*q == q*q*p/(8*l) and Q1/2*q >= 4*l*Q2 and Q1 >= Q2 >= l**3
    assert Fr(1, K) <= th
    assert (l-1)+3 < 4*l and l + l**3 + l**2 <= 3*l**3
    rho = Fr(13, 100*l); assert rho*rho == 169*th and rho <= Fr(9, 10)
    assert (l-1)*(3*rho*p+1) < Fr(39,100)*p + l < p
    assert 2*(1-th) - Fr(102,100) > Fr(81,100)
    k = math.floor(Fr(9,10)/rho); assert k >= Fr(45,100)/rho and k*rho <= Fr(9,10)
    assert Fr(p, k) <= Fr(20,9)*rho*p <= 3*rho*p
assert (13-2*math.sqrt(10)) > 6 and 36/2-1 > 1
print("1. constants ok for l = 1..60")

# ---- 2. (1.3) with l = floor(log p /(10 loglog p)): from which log p on? ------
mp.dps = 30
def ok13(L):
    l = int(floor(L/(10*log(L))))
    if l < 1: return None
    return L/2 >= 2*l*log(2*mpf(10)**4*l*l) + log(32*mpf(10)**4*mpf(l)**5)
bad = [e for e in np.arange(1.0, 400.0, 0.05) if ok13(mpf(10)**mpf(float(e))) is False]
print("2. last failing log10(log p) on the grid:", max(bad) if bad else None,
      "; ratio rhs/log p at log p=1e300:",
      float((2*floor(mpf(10)**300/(10*log(mpf(10)**300)))*log(2*mpf(10)**4*(mpf(10)**300/(10*log(mpf(10)**300)))**2))/mpf(10)**300))

# ---- 3. identities and lemmas (general parameters) on random Sidon sets ------
def sidon_greedy(N, order):
    A, D = [], set()
    for x in order:
        new = [abs(x-y) for y in A]
        if len(set(new)) == len(new) and not D & set(new) and 0 not in new:
            A.append(x); D |= set(new)
    return sorted(A)
def is_prime(n): return n > 1 and all(n % d for d in range(2, int(n**.5)+1))
def is_sidon_mod(C, p):
    s = [(x+y) % p for i, x in enumerate(C) for y in C[i:]]
    return len(set(s)) == len(s)
cnt = 0; mindef = 9
for trial in range(120):
    N = random.choice([20, 40, 60, 100, 150, 250])
    ps = [p for p in range(4*N+1, 8*N) if is_prime(p)]
    p = random.choice([ps[0], ps[-1], random.choice(ps)])
    order = list(range(1, N+1))
    if trial % 3: random.shuffle(order)
    A = sidon_greedy(N, order); a = len(A)
    ind = np.zeros(p, dtype=np.int64); ind[A] = 1
    h = np.array([int(ind @ np.roll(ind, t)) for t in range(p)])
    F = {(x-y) % p for x in A for y in A if x != y}
    assert len(F) == a*(a-1) < p/2 and 0 not in F and all((-f) % p in F for f in F)
    assert h[0] == a and all(h[t] == (t in F) for t in range(1, p))
    assert a < math.sqrt(p) or p < 12
    V = np.array([[ind[(z+x) % p] for z in range(p)] for x in range(p)], dtype=float)
    def u(X): return V[list(X)].mean(axis=0)
    def e(X, Y): return sum((x-y) % p not in F for x in X for y in Y)/(len(X)*len(Y))
    # X: random / interval / locally optimised for small defect
    size = random.randint(2, max(3, min(p//2, 6*a)))
    kind = trial % 4
    if kind == 0: X = random.sample(range(p), size)
    elif kind == 1: X = list(range(size))
    else:
        X = [0]
        M = np.array(h, float)
        score = np.array([h[(x-0) % p] for x in range(p)], float)
        while len(X) < size:
            sc = score.copy(); sc[X] = -1
            b = int(np.argmax(sc + 1e-6*np.random.rand(p))); X.append(b)
            score += np.array([h[(x-b) % p] for x in range(p)])
    Y = random.sample(range(p), size)
    uX, uY = u(X), u(Y)
    inter = len(set(X) & set(Y))
    assert abs(uX@uY - (1 - e(X, Y) + a*inter/(len(X)*len(Y)))) < 1e-9
    t = random.randrange(p); Xt = [(x+t) % p for x in X]; Yt = [(y+t) % p for y in Y]
    assert abs(u(Xt)@u(Yt) - uX@uY) < 1e-9
    d = 1 - uX@uX; eta = a/len(X); mindef = min(mindef, d)
    # Lemma 2, general form: nonneg numbers 1+eta-<v_x,u_X> with mean eta+d
    w = 1 + eta - V[X]@uX; assert w.min() > -1e-9 and abs(w.mean()-(eta+d)) < 1e-9
    thr = 2.5*(eta+d); Xs = [x for x, ww in zip(X, w) if ww <= thr + 1e-12]
    assert len(Xs) >= 0.6*len(X) - 1e-9
    for _ in range(5):
        Z = random.sample(Xs, random.randint(1, len(Xs))); uZ = u(Z)
        assert np.sum((uZ-uX)**2) <= (1+a/len(Z)) + uX@uX - 2*(1+eta-thr) + 1e-9
    # Lemma 3, general form
    U = np.array([u([(x+s) % p for x in X]) for s in range(p)]) if p < 700 else None
    if U is not None:
        D = np.sqrt(np.maximum(0, ((U-uX)**2).sum(axis=1)))
        assert abs((D**2).mean() - (2*uX@uX - 2*a*a/p)) < 1e-9
        top = D.max()
        for rho in np.linspace(top/30, top*0.999, 25):
            k = math.ceil(top/rho) - 1           # k rho < top
            if k >= 1:
                S = int((D <= rho + 1e-12).sum())
                assert k*(S-1)+1 < p, (p, k, S)
        s, r = random.randrange(p), random.randrange(p)
        assert D[(s+r) % p] <= D[s] + D[r] + 1e-9
    cnt += 1
print("3. identities and Lemmas 2,3 (general form) ok on", cnt, "instances; least defect met", round(mindef, 3))

# ---- 4. Lemma 1 selection rule + Section 5 translate, end to end -------------
best = {}
for N in (200, 1000, 5000, 20000):
    p = next(p for p in range(4*N+1, 8*N) if is_prime(p))
    order = list(range(1, N+1)); random.shuffle(order)
    A = sidon_greedy(N, order if N <= 5000 else range(1, N+1))
    F = {(x-y) % p for x in A for y in A if x != y}
    W = set(range(p)); C = []
    while True:
        forb = set(C) | {(r+s-t) % p for r in C for s in C for t in C}
        inv2 = (p+1)//2
        forb |= {(r+s)*inv2 % p for r in C for s in C}
        cand = list(W - forb)
        if not cand: break
        x = random.choice(cand); C.append(x)
        W = {y for y in W if (y-x) % p not in F}
    assert is_sidon_mod(C, p) and all((x-y) % p not in F for x in C for y in C)
    s = max(range(p), key=lambda s: sum(1 <= (c-s) % p <= N for c in C))
    B = [(c-s) % p for c in C if 1 <= (c-s) % p <= N]
    assert len(B)*p >= len(C)*N
    dA = {x-y for x in A for y in A}; dB = {x-y for x in B for y in B}
    assert dA & dB == {0} and len(dB) == len(B)*(len(B)-1)+1
    best[N] = (len(A), len(C), len(B))
print("4. end to end (N: |A|,|C|,|B|):", best)

# ---- 5. the statement for small N by exhaustion over maximal Sidon sets ------
def maximal_rulers(N):
    """difference sets of all Sidon A in {1..N} (inclusion-maximal A only)"""
    out = set()
    def rec(A, D, last):
        ext = False
        for x in range(1, N+1):
            if x in A: continue
            new = [abs(x-y) for y in A]
            if len(set(new)) == len(new) and not D & set(new):
                ext = True
                if x > last: rec(A+[x], D | set(new), x)
        if not ext: out.add(frozenset(D))
    rec([], frozenset(), 0)
    return out
def hasB(D, N, M):
    free = [d for d in range(1, N) if d not in D]; fs = set(free)
    def rec(B, DB):
        if len(B) == M: return True
        for x in range(B[-1]+1, N+1):
            new = [x-y for y in B]
            if all(d in fs and d not in DB for d in new) and rec(B+[x], DB | set(new)): return True
        return False
    return rec([1], set())
for M, top in ((2, 26), (3, 26), (4, 26)):
    fails = [N for N in range(1, top+1) if not all(hasB(D, N, M) for D in maximal_rulers(N))]
    print(f"5. M={M}: N<= {top} where some Sidon A has no B:", fails); sys.stdout.flush()
