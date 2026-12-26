# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy"]
# ///
"""Independent numerical checks of proof.md for problem 42 (referee proof1).

1. Identity (1.2), Gram matrix, translation invariance, mean of D^2 (exact integers).
2. Lemma 2 and Lemma 3 conclusions with free theta on random and structured X.
3. The full inequality ledger, with exact rationals / high precision.
4. Threshold of (1.3) with ell = floor(0.1 log p / log log p).
5. Greedy construction for small N: size of a Sidon C with C - C off F.
"""
import math, random
from fractions import Fraction as Fr
import numpy as np

random.seed(4242)


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))


def bertrand(N):
    return next(p for p in range(4 * N + 1, 8 * N) if is_prime(p))


def random_sidon(N, tries=None):
    A, D = [], set()
    xs = list(range(1, N + 1))
    random.shuffle(xs)
    for x in xs:
        new = [abs(x - y) for y in A]
        if len(set(new)) == len(new) and not (set(new) & D):
            A.append(x)
            D |= set(new)
    return sorted(A)


def erdos_turan(q):
    """2qk + (k^2 mod q), Sidon in [1, 2q^2]."""
    return sorted(2 * q * k + (k * k) % q + 1 for k in range(q))


def setup(A, p):
    F = {(x - y) % p for x in A for y in A if x != y}
    h = np.zeros(p, dtype=np.int64)
    for x in A:
        for y in A:
            h[(x - y) % p] += 1
    return F, h


def ip(X, Y, h, p):
    s = sum(int(h[(x - y) % p]) for x in X for y in Y)
    return Fr(s, len(X) * len(Y))


def check_identities():
    n = 0
    for _ in range(40):
        N = random.randint(8, 60)
        A = random_sidon(N)
        p = bertrand(N)
        a = len(A)
        F, h = setup(A, p)
        assert len(F) == a * (a - 1) <= 2 * N - 2 and 0 not in F
        assert F == {-f % p for f in F}
        assert h[0] == a and all(h[t] == (t in F) for t in range(1, p))
        if p >= 12:
            assert a * a < p
        ind = np.zeros((p, p), dtype=np.int64)
        for x in range(p):
            for z in range(p):
                ind[x, z] = ((z + x) % p) in set(A)
        G = ind @ ind.T
        assert all(G[x, y] == h[(x - y) % p] for x in range(p) for y in range(p))
        X = random.sample(range(p), random.randint(1, p))
        Y = random.sample(range(p), random.randint(1, p))
        e = Fr(sum((x - y) % p not in F for x in X for y in Y), len(X) * len(Y))
        assert ip(X, Y, h, p) == 1 - e + Fr(a * len(set(X) & set(Y)), len(X) * len(Y))
        # mean over t of <u_X, u_{X+t}> = a^2/p
        tot = sum(ip(X, [(x + t) % p for x in X], h, p) for t in range(p))
        assert tot == a * a
        n += 1
    print("identities: ok on", n, "instances")


def check_lemmas():
    """Lemma 2 / 3 with theta free: hypotheses 1/K<=theta, def(X)<=theta."""
    cnt2 = cnt3 = 0
    worst3 = 0.0
    worst2 = 0.0
    for _ in range(60):
        q = random.choice([5, 7, 11, 13])
        A = random.choice([erdos_turan(q), random_sidon(2 * q * q)])
        N = max(A)
        p = bertrand(N)
        a = len(A)
        F, h = setup(A, p)
        hv = h.astype(float)
        # structured X: sets with small defect are nearly cliques of F
        kind = random.randint(0, 3)
        if kind == 0:
            X = random.sample(range(p), random.randint(2, p // 2))
        elif kind == 1:
            X = list(A)
        elif kind == 2:
            L = random.randint(2, p // 3)
            X = list(range(L))
        else:
            base = random.randrange(p)
            X = [base]
            cand = list(range(p))
            random.shuffle(cand)
            for c in cand:
                if c not in X and all((c - x) % p in F for x in X):
                    X.append(c)
        M = np.array([[hv[(x - y) % p] for y in X] for x in X])
        nu2 = M.mean()
        de = 1 - nu2
        # Lemma 3 needs def<=theta and only uses mean D^2 = 2|u|^2-2a^2/p
        corr = np.zeros(p)
        ix = np.zeros(p)
        ix[X] = 1
        fx = np.fft.fft(ix)
        auto = np.real(np.fft.ifft(np.abs(fx) ** 2))
        inner = np.real(np.fft.ifft(np.fft.fft(auto) * np.fft.fft(hv))) / len(X) ** 2
        D = np.sqrt(np.maximum(0, 2 * nu2 - 2 * inner))
        assert abs((D**2).mean() - (2 * nu2 - 2 * a * a / p)) < 1e-6
        # triangle inequality on the group
        for _ in range(200):
            s, t = random.randrange(p), random.randrange(p)
            assert D[(s + t) % p] <= D[s] + D[t] + 1e-7
        top = D.max()
        if top > 0:
            for frac in (0.05, 0.1, 0.2, 0.4, 0.7, 0.99):
                rho = frac * top
                k = int(top * 0.999999 / rho)
                size = int((D <= rho).sum())
                assert k * (size - 1) + 1 < p + 1e-9, (k, size, p)
                worst3 = max(worst3, size / (3 * rho / (0.9 * top) * p + 1) if top else 0)
                cnt3 += 1
        # Lemma 2 with eta = max(def, a/|X|)
        eta = max(de, a / len(X))
        if eta < 0.4:
            row = M.mean(axis=1)
            Xs = [i for i in range(len(X)) if row[i] >= 1 - 4 * eta]
            assert len(Xs) >= 3 * len(X) / 5 - 1e-9
            for _ in range(20):
                Y = random.sample(Xs, random.randint(max(1, len(Xs) // 2), len(Xs)))
                nY = M[np.ix_(Y, Y)].mean()
                eta2 = max(eta, a / len(Y))
                d2 = nY + nu2 - 2 * M[Y].mean()
                assert d2 <= 2 * (1 + eta2) - 2 * (1 - 4 * eta) + 1e-9
                worst2 = max(worst2, d2 / (10 * eta2))
                cnt2 += 1
    print("lemma 3 checks:", cnt3, " lemma 2 checks:", cnt2, " worst ratio lemma 2:", round(worst2, 3))


def check_ledger():
    for l in range(1, 400):
        th = Fr(1, 10**4 * l * l)
        K = 10**4 * l**3
        assert Fr(1, K) <= th
        rho = Fr(13, 100 * l)
        assert rho * rho == 169 * th and rho <= Fr(9, 10)
        # (13 - 2 sqrt10) > 6  <=>  7/2 > sqrt 10
        assert Fr(49, 4) > 10
        assert 18 * th - th > th
        assert l + l**3 + l * l <= 3 * l**3
        assert (l - 1) + 3 < 4 * l
        assert 2 * (1 - th) - Fr(102, 100) > Fr(81, 100)
        # |S| <= 3 rho p + 1 = 0.39 p / l + 1
        assert 3 * rho == Fr(39, 100 * l)
    # a^2 < 0.51 p for p >= 10^4 : p/2 + sqrt p <= 0.51 p
    assert Fr(1, 2) * 10**4 + 100 == Fr(51, 100) * 10**4
    # floor(x) >= x/2 for x>=1; 1/0.45 = 20/9 <= 3
    assert Fr(20, 9) == 1 / Fr(45, 100)
    print("ledger: ok")


def check_threshold():
    """(1.3) in logs with ell = floor(0.1 log p/log log p); L = log p."""
    def ok(L):
        l = int(0.1 * L / math.log(L))
        if l < 1:
            return None
        lhs = 0.5 * L
        rhs = 2 * l * math.log(2e4 * l * l) + math.log(32e4 * l**5)
        return lhs >= rhs
    L, last_bad = 10.0, None
    while L < 1e60:
        r = ok(L)
        if r is not True:
            last_bad = L
        L *= 1.0005
    print("(1.3): last failure on the grid up to log p = 1e60 is log p =", last_bad)
    for L in (1e6, 1e12, 1e30, 1e100, 1e250):
        l = 0.1 * L / math.log(L)
        rhs = 2 * l * (math.log(2e4) + 2 * math.log(l)) + math.log(32e4) + 5 * math.log(l)
        print("   log p = %.0e  rhs/log p = %.4f (needs <= 0.5)" % (L, rhs / L))


def greedy_sizes():
    for q in (7, 13, 23, 31, 43, 61):
        A = erdos_turan(q)
        N = max(A)
        p = bertrand(N)
        F, h = setup(A, p)
        best = 0
        for _ in range(10):
            C, DC = [], set()
            xs = list(range(p))
            random.shuffle(xs)
            for x in xs:
                nd = [(x - y) % p for y in C] + [(y - x) % p for y in C]
                if len(set(nd)) == len(nd) and not (set(nd) & DC) and not (set(nd) & F):
                    C.append(x)
                    DC |= set(nd)
            for x in C:
                for y in C:
                    assert x == y or (x - y) % p not in F
            # pull back to {1..N} exactly as in Section 5
            I = set(range(1, N + 1))
            B = max(([v for v in ((c - s) % p for c in C) if v in I] for s in range(p)), key=len)
            assert 8 * len(B) > len(C)
            dB = {x - y for x in B for y in B if x != y}
            assert len(dB) == len(B) * (len(B) - 1)
            assert not dB & {x - y for x in A for y in A if x != y}
            best = max(best, len(B))
        print("  N=%d p=%d |A|=%d greedy |C|=%d best |B|=%d" % (N, p, len(A), len(C), best))


def exhaustive_small():
    """M=2, M=3: which N admit a nonempty Sidon A with no B (sanity of the statement)."""
    for N in range(2, 25):
        bad2 = bad3 = tot = 0
        def rec(start, A, D):
            nonlocal bad2, bad3, tot
            if A:
                tot += 1
                free = [d for d in range(1, N) if d not in D]
                fs = set(free)
                if not free:
                    bad2 += 1
                if not any(d1 < d2 and d1 + d2 in fs for d1 in free for d2 in free if d1 + d2 < N):
                    bad3 += 1
            for x in range(start, N + 1):
                nd = [x - y for y in A]
                if not (set(nd) & D):
                    rec(x + 1, A + [x], D | set(nd))
        rec(1, [], set())
        print("  N=%d sidon sets=%d no B of size 2: %d, size 3: %d" % (N, tot, bad2, bad3))


check_identities()
check_lemmas()
check_ledger()
check_threshold()
greedy_sizes()
exhaustive_small()
