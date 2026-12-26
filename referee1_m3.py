# /// script
# requires-python = ">=3.10"
# dependencies = ["python-sat"]
# ///
"""M = 3: for which N does some Sidon A in {1..N} meet every triple {k,l,k+l}, k<l, k+l<=N-1 ?"""
import sys, time
from itertools import combinations
from pysat.solvers import Cadical153
def solve(N):
    x = lambda i: i                 # 1..N
    d = lambda k: N + k             # 1..N-1
    n = 2*N; cl = []
    for k in range(1, N):
        ps = []
        for i in range(1, N-k+1):
            n += 1; ps.append(n)    # pair variable (i, i+k)
            cl += [[-n, x(i)], [-n, x(i+k)], [n, -x(i), -x(i+k)]]
        cl.append([-d(k)] + ps)
        cl += [[-a, -b] for a, b in combinations(ps, 2)]   # Sidon: difference k at most once
    for k in range(1, N):
        for l in range(k+1, N-k): cl.append([d(k), d(l), d(k+l)])
    with Cadical153(bootstrap_with=cl) as s:
        r = s.solve(); m = s.get_model() if r else None
    return [i for i in range(1, N+1) if m[i-1] > 0] if r else None
def verify(A, N):
    D = [b-a for a, b in combinations(A, 2)]
    assert len(set(D)) == len(D); D = set(D)
    assert all(k in D or l in D or k+l in D for k in range(1, N) for l in range(k+1, N-k))
t0 = time.time()
for N in range(4, 80):
    A = solve(N)
    if A: verify(A, N)
    print(N, A if A else "no such A (M=3 holds)", round(time.time()-t0, 1)); sys.stdout.flush()
    if time.time()-t0 > 500: break
