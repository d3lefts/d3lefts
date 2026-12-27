#!/usr/bin/env python3
"""Exact finite checks of the parity certificate and actual-history characters.
Does not certify topological existence or independent proof review.
"""
from math import comb
from fractions import Fraction as F
from random import Random
import json

def expected(n):
    a=n-1
    return a-(1 << (a.bit_length()-1)) in (0,1)

def pairs(n):
    a=n-1
    return [(p,q) for p in range(min(3,a)+1) for q in range(min(3-p,a)+1)]

def parity(n,p,q):
    return not ((n-1-p)&(n-1-q))

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def scale(a,c): return tuple(c*x for x in a)

def row(h,n,j):
    # Deliberately history dependent; exact rational coefficients.
    return tuple(F(i+j+1,5)+sum((k+1)*(i+1)*x for k,x in enumerate(h)) for i in range(n))

def out(h,x,j):
    if j<3: return dot(row(h,len(x),j),x)**2
    # A continuous even, nonquadratic response; not an oriented row.
    return (1+sum(h))*sum((i+1)*v**4 for i,v in enumerate(x)) + dot(x,x)

def transcript(x):
    h=()
    for j in range(6): h=h+(out(h,x,j),)
    return h

def character(u,v):
    x,y=add(u,v),add(u,neg(v))
    h,k=transcript(x),transcript(y)
    gs=[]
    for j in range(6):
        if j<3:
            b=scale(add(row(h[:j],len(u),j),row(k[:j],len(u),j)),F(1,2))
            gs.append(dot(b,u) if j<2 else dot(b,v))
        else: gs.append(h[j]-k[j])
    return tuple(gs)

def main():
    comparisons=0
    for n in range(2,257):
        for p,q in pairs(n):
            assert bool(comb(2*n-2-p-q,n-1-p)%2)==parity(n,p,q)
            comparisons+=1
    for n in range(2,8193):
        assert any(parity(n,p,q) for p,q in pairs(n))==expected(n)
    assert comb(3,0)%2==1 and comb(6,3)%2==0
    assert [n for n in range(2,33) if expected(n)]==[2,3,4,5,6,9,10,17,18]
    rng=Random(20261124); character_checks=0; polarization_checks=0
    for _ in range(120):
        u=tuple(F(rng.randint(-3,3),5) for i in range(4)); v=tuple(F(rng.randint(-3,3),5) for i in range(4))
        g=character(u,v)
        for su,sv in ((-1,1),(1,-1),(-1,-1)):
            assert character(scale(u,su),scale(v,sv))==tuple(g[i]*(su if i<2 else sv if i==2 else su*sv) for i in range(6))
            character_checks+=1
        A=[[F(rng.randint(-4,4),7) for j in range(4)] for i in range(4)]
        Q=[[A[i][j]+A[j][i] for j in range(4)] for i in range(4)]
        def bilinear(a,b):return sum(a[i]*Q[i][j]*b[j] for i in range(4) for j in range(4))
        x,y=add(u,v),add(u,neg(v))
        assert bilinear(x,x)-bilinear(y,y)==4*bilinear(u,v)
        polarization_checks+=1
    print(json.dumps({'status':'PASS','scope':'exact finite diagnostics only','binomial_comparisons':comparisons,'dimensions_checked':8191,'mixed_parity_checks':character_checks,'quadratic_polarization_checks':polarization_checks,'covered_through_32':[n for n in range(2,33) if expected(n)]},indent=2))
if __name__=='__main__': main()
