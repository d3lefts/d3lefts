"""Exact sign/nullspace decision for real binomial template admissibility."""
from fractions import Fraction as Q
from itertools import product
from math import lcm
import random
from pathlib import Path
import sys

def kernel_certificate(A, n):
    M = [list(map(Q, row)) for row in A]
    E = [[Q(int(i == j)) for j in range(len(M))] for i in range(len(M))]
    pivots = []
    r = 0
    for j in range(n):
        p = next((i for i in range(r,len(M)) if M[i][j]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        E[r], E[p] = E[p], E[r]
        v = M[r][j]
        M[r] = [x/v for x in M[r]]
        E[r] = [x/v for x in E[r]]
        for i in range(len(M)):
            if i != r:
                w = M[i][j]
                M[i] = [a-w*b for a,b in zip(M[i],M[r])]
                E[i] = [a-w*b for a,b in zip(E[i],E[r])]
        pivots.append(j)
        r += 1
    out = []
    C = []
    D = [[Q(0)]*len(M) for _ in range(n)]
    for i,j in enumerate(pivots):
        D[j] = E[i]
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
        C.append([Q(1,den) if l == j else Q(0) for l in range(n)])
    assert check_kernel_certificate(A,n,out,C,D)
    return out,C,D

def check_kernel_certificate(A,n,B,C,D):
    if any(sum(A[j][i]*b[i] for i in range(n)) != 0 for j in range(len(A)) for b in B):
        return False
    return all(sum(B[k][i]*C[k][l] for k in range(len(B))) +
               sum(D[i][j]*A[j][l] for j in range(len(A))) == int(i == l)
               for i in range(n) for l in range(n))

def basis(A,n):
    return kernel_certificate(A,n)[0]

def lean_value(v):
    v = Q(v)
    if v.denominator == 1:
        return str(v.numerator)
    return f"({v.numerator}/{v.denominator})"

def lean_matrix(M):
    return "![" + ", ".join("![" + ", ".join(lean_value(v) for v in row) + "]" for row in M) + "]"

def emit_control(A,n):
    B,C,D = kernel_certificate(A,n)
    m,k = len(A),len(B)
    return (f"#guard checkKernelCertificate (I := Fin {n}) (J := Fin {m}) (B := Fin {k})\n"
            f"  ({lean_matrix(A)} : Fin {m} → Fin {n} → ℤ)\n"
            f"  ({lean_matrix(B)} : Fin {k} → Fin {n} → ℤ)\n"
            f"  ({lean_matrix(C)} : Fin {k} → Fin {n} → ℚ)\n"
            f"  ({lean_matrix(D)} : Fin {n} → Fin {m} → ℚ)\n")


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
    lean_controls=[]
    for d in (1,2):
        for _ in range(400):
            U=tuple(i for i in range(2*d) if rng.randrange(4))
            A=tuple(tuple(rng.randrange(-3,4) for _ in U) for _ in range(rng.randrange(5)))
            eta=tuple(rng.choice((-1,1)) for _ in A)
            w=decision(d,U,A,eta)
            v=brute(d,U,A,eta)
            cases+=1
            if len(sys.argv)==3 and sys.argv[1]=="--emit-lean":
                lean_controls.append(emit_control(A,len(U)))
            positive+=w is not None
            brutepos+=v is not None
            assert v is None or w is not None
    # Deliberate integer kernel witness larger than the bounded grid.
    assert decision(1,(0,1),((5,-3),),(1,)) is not None
    assert brute(1,(0,1),((5,-3),),(1,)) is None
    # Exact diagonal and contradictory phase negative controls.
    assert decision(1,(0,1),((1,-1),),(1,)) is None
    assert decision(1,(0,1),((0,0),),(-1,)) is None
    # Corrupt a reconstruction coefficient: the exact matrix check must reject it.
    B,C,D = kernel_certificate(((1,-1),),2)
    C[0][0] += 1
    assert not check_kernel_certificate(((1,-1),),2,B,C,D)
    if len(sys.argv)==3 and sys.argv[1]=="--emit-lean":
        Path(sys.argv[2]).write_text("import Nightfall.KernelCertificate\nimport Mathlib.Data.Fin.VecNotation\nopen Nightfall.Recoverability\n" +
            "\n".join(lean_controls) +
            "\n#guard !(checkKernelCertificate (I := Fin 1) (J := Fin 0) (B := Fin 0) ![] ![] ![] ![![]])\n")
    print(f"PASS {cases} finite reconstruction matrix certificates; corrupted certificate rejected")
    print(f"PASS {cases} seeded exact systems; decision positives {positive}; bounded search positives {brutepos}; 3 targeted controls")
