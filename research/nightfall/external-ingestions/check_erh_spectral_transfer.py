"""Author-side finite tests of ERH-inspired spectral transfer; not a theorem verifier.
Run: python3 research/nightfall/external-ingestions/check_erh_spectral_transfer.py
Numerical cap test requires numpy; exact off-diagonal and obstruction tests use stdlib.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
import math

SEED = 261101389

def exact_tests():
    rng = Random(SEED)
    count = 0
    for r in range(1, 7):
        signs = list(product((-1, 1), repeat=r))
        for _ in range(40):
            matrices = []
            for _ in range(rng.randrange(1, 8)):
                G = [[rng.randrange(-3, 4) for j in range(r)] for k in range(r)]
                matrices.append([[sum(G[i][k]*G[j][k] for k in range(r)) for j in range(r)] for i in range(r)])
            m = max(sum(A[i][i] for i in range(r)) for A in matrices)
            avg = F(sum(max(sum(e[i]*A[i][j]*e[j] for i in range(r) for j in range(r)) for A in matrices) for e in signs), len(signs))
            energy = sum(A[i][j]**2 for A in matrices for i in range(r) for j in range(r) if i != j)
            assert max(avg-m, 0)**2 <= 2*energy
            comm = sum((i-j)**2*A[i][j]**2 for A in matrices for i in range(r) for j in range(r))
            assert energy <= comm
            count += 1
    print("exact offdiagonal and commutator controls:", count)
    for r in (2, 4, 8):
        signs = list(product((-1, 1), repeat=r))
        reps = [s for s in signs if s[0] == 1]
        assert all(max(sum(a*b for a,b in zip(s,e))**2 for s in reps) == r*r for e in signs)
        print("exact rank-one sign obstruction:", r, "max/m", r, "p/m", len(reps))

def numerical_tests():
    import numpy as np
    rng = np.random.default_rng(SEED)
    checks = 0
    slack = float("inf")
    for r in range(1, 9):
        signs = np.array(list(product((-1, 1), repeat=r)))
        for _ in range(100):
            matrices = []
            for _ in range(int(rng.integers(1, 16))):
                G = rng.integers(-3, 4, size=(r, int(rng.integers(1, r+1))))
                matrices.append(G @ G.T)
            m = max(np.trace(A) for A in matrices)
            p = sum(np.trace(A) for A in matrices)
            b = max(np.linalg.eigvalsh(A)[-1] for A in matrices)
            if m == 0:
                continue
            actual = np.max([np.einsum("ni,ij,nj->n", signs, A, signs) for A in matrices], axis=0).mean()
            u = math.log(2)*m/(2*b)
            q = p/m
            bound = 4*b*math.log1p(q*math.expm1(u))
            coarse = 2*math.log(2)*m + 4*b*math.log(q)
            assert actual <= bound + 1e-9 and bound <= coarse + 1e-9
            checks += 1
            slack = min(slack, (bound-actual)/m)
    print("numerical spectral-cap checks:", checks, "min normalized slack", slack)

if __name__ == "__main__":
    exact_tests()
    numerical_tests()
