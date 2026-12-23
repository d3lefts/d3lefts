#!/usr/bin/env python3
"""Exact finite alphabet tests over Q and Q(i), not a proof of the external power-sum theorem."""
from fractions import Fraction as F
from itertools import product
from math import gcd

def add(a,b): return a[0]+b[0], a[1]+b[1]
def neg(a): return -a[0],-a[1]
def sub(a,b): return add(a,neg(b))
def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def div(a,b):
    d=b[0]**2+b[1]**2
    return (F(a[0]*b[0]+a[1]*b[1],d), F(a[1]*b[0]-a[0]*b[1],d))
def power(a,n):
    out=(1,0)
    for _ in range(n): out=mul(out,a)
    return out
zero=(0,0)
for name,roots in [("Q",[(1,0),(-1,0)]),("Q(i)",[(1,0),(0,1),(-1,0),(0,-1)])]:
    A=[zero,*roots]
    D={sub(a,b) for a in A for b in A}-{zero}
    E={div(a,b) for a in D for b in D}|{zero}
    assert len(E)==(7 if name=="Q" else 21)
    print(name,"nonzero differences",len(D),"exceptional coefficients",len(E))
    # Every exceptional coefficient has an explicit finite-alphabet collision.
    for k in E:
        seen={}
        collision=False
        for a,b in product(A,repeat=2):
            y=add(a,mul(k,b))
            if y in seen and seen[y]!=(a,b): collision=True
            seen[y]=a,b
        assert collision
    for n in range(1,13):
        assert (len({power(a,n) for a in roots})==len(roots))==(gcd(n,len(roots))==1)
    for r in range(1,7):
        seen=set()
        for x in product(A,repeat=r):
            v=(0,0)
            for j,a in enumerate(x): v=add(v,mul((3**j,0),a))
            assert v not in seen
            seen.add(v)
        assert len(seen)==len(A)**r
    print(name,"finite weighted maps injective for arities 1..6, weights 3^j;",len(A)**6,"at arity 6")
    # Control: weights 1,2 are not injective (already over Q).
    assert add((1,0),mul((2,0),(0,0)))==add((-1,0),mul((2,0),(1,0)))
print("PASS finite arithmetic only; no verification of asymptotic noncancellation.")
