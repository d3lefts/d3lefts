#!/usr/bin/env python3
"""Exact integer rank witness for the two-observable quantum curvature design.
Use unnormalized A=diag(0,...,d-1), B=star adjacency; multiplying readouts by
nonzero scalars does not affect rank. Double the pure-state expectations to
keep all arithmetic integral. Compute the commutator independently of the
closed-form decoder.
"""
from itertools import combinations
from fractions import Fraction
def zero(d): return [[(0,0) for _ in range(d)] for __ in range(d)]
def comm_i(F,O):
    d=len(F)
    # O real integer. Compute i(F O - O F) exactly as Gaussian-integer pairs.
    R=zero(d)
    for a in range(d):
        for b in range(d):
            x=sum(F[a][c][0]*O[c][b]-O[a][c]*F[c][b][0] for c in range(d))
            y=sum(F[a][c][1]*O[c][b]-O[a][c]*F[c][b][1] for c in range(d))
            R[a][b]=(-y,x)
    return R
def e2(X,a,b,imag=False):
    diag=X[a][a][0]+X[b][b][0]
    return diag-2*X[a][b][1] if imag else diag+2*X[a][b][0]
def verify(d):
    A=[[a if a==b else 0 for b in range(d)] for a in range(d)]
    B=[[int((a==d-1)!=(b==d-1)) for b in range(d)] for a in range(d)]
    basis=[]
    for a,b in combinations(range(d),2):
        F=zero(d); F[a][b]=(1,0); F[b][a]=(1,0); basis.append(F)
        F=zero(d); F[a][b]=(0,1); F[b][a]=(0,-1); basis.append(F)
    for a in range(d-1):
        F=zero(d); F[a][a]=(1,0); F[-1][-1]=(-1,0); basis.append(F)
    for F in basis:
        X=comm_i(F,A); Y=comm_i(F,B)
        E=zero(d)
        for a,b in combinations(range(d),2):
            x=-Fraction(e2(X,a,b,True),2*(b-a))
            y=-Fraction(e2(X,a,b),2*(b-a))
            E[a][b]=(x,y); E[b][a]=(x,-y)
        XE=comm_i(E,B)
        r=[Fraction(e2(XE,a,d-1,True)-e2(Y,a,d-1,True),2) for a in range(d-1)]
        last=-sum(r)/d
        E[-1][-1]=(last,0)
        for a in range(d-1): E[a][a]=(r[a]+last,0)
        assert E==F
    return len(basis)
if __name__=='__main__':
    total=0
    for d in range(2,11):
        n=verify(d); total+=n; print(f"PASS d={d}: all {n} traceless Hermitian basis directions")
    print(f"PASS {total} exact basis-direction reconstructions")
