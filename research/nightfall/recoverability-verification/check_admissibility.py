"""Exact sign/nullspace decision for real binomial template admissibility."""
from fractions import Fraction as Q
from itertools import product
from math import lcm
import random

def basis(A, n):
    M = [list(map(Q, row)) for row in A]
    pivots = []
    r = 0
    for j in range(n):
        p = next((i for i in range(r,len(M)) if M[i][j]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        v = M[r][j]
        M[r] = [x/v for x in M[r]]
        for i in range(len(M)):
            if i != r:
                w = M[i][j]
                M[i] = [a-w*b for a,b in zip(M[i],M[r])]
        pivots.append(j)
        r += 1
    out = []
    for j in range(n):
        if j in pivots:
            continue
        b = [Q(0)]*n
        b[j] = Q(1)
        for i,k in enumerate(pivots):
            b[k] = -M[i][j]
        den = lcm(*(v.denominator for v in b))
        b = tuple(int(v*den) for v in b)
        assert all(sum(a*v for a,v in zip(row,b)) == 0 for row in A)
        out.append(b)
    return out

def monomial(w,row):
    a = Q(1)
    for t,p in zip(w,row):
        a *= t**p
    return a

def exact_point(U,sign,logs,d):
    w = [Q(0)]*(2*d)
    for i,s,l in zip(U,sign,logs):
        w[i]=s*Q(2)**l
    return tuple(w)

def decision(d,U,A,eta):
    n = len(U)
    B = basis(A,n)
    for sign in product((-1,1),repeat=n):
        if not all(monomial(tuple(map(Q,sign)),r)==e for r,e in zip(A,eta)):
            continue
        for logs in [(0,)*n,*B]:
            w = exact_point(U,sign,logs,d)
            if w[:d]!=w[d:]:
                assert all(monomial(tuple(w[i] for i in U),r)==e for r,e in zip(A,eta))
                return w
    return None

def brute(d,U,A,eta):
    for s in product((-1,1),repeat=len(U)):
        if not all(monomial(tuple(map(Q,s)),r)==e for r,e in zip(A,eta)):
            continue
        for b in product(range(-2,3),repeat=len(U)):
            if any(sum(x*y for x,y in zip(b,r)) for r in A):
                continue
            w=exact_point(U,s,b,d)
            if w[:d]!=w[d:]:
                return w
    return None

if __name__ == "__main__":
    rng=random.Random(20261222)
    cases=positive=brutepos=0
    for d in (1,2):
        for _ in range(400):
            U=tuple(i for i in range(2*d) if rng.randrange(4))
            A=tuple(tuple(rng.randrange(-3,4) for _ in U) for _ in range(rng.randrange(5)))
            eta=tuple(rng.choice((-1,1)) for _ in A)
            w=decision(d,U,A,eta)
            v=brute(d,U,A,eta)
            cases+=1
            positive+=w is not None
            brutepos+=v is not None
            assert v is None or w is not None
    # Deliberate integer kernel witness larger than the bounded grid.
    assert decision(1,(0,1),((5,-3),),(1,)) is not None
    assert brute(1,(0,1),((5,-3),),(1,)) is None
    # Exact diagonal and contradictory phase negative controls.
    assert decision(1,(0,1),((1,-1),),(1,)) is None
    assert decision(1,(0,1),((0,0),),(-1,)) is None
    print(f"PASS {cases} seeded exact systems; decision positives {positive}; bounded search positives {brutepos}; 3 targeted controls")
