#!/usr/bin/env python3
"""Exact rational certification of signed example S_infty, and Poisson identity.
Uses Machin's arctangent identity and Taylor-series enclosures. No floating point.
"""
from fractions import Fraction as F
from math import factorial, isqrt, comb
from collections import defaultdict
S=10**36

def down(x):
    x=F(x)*S
    return F(x.numerator//x.denominator,S)
def up(x): return -down(-x)

def atan_bounds(q, n=40):
    x=F(1,q)
    a=sum(((-1)**k*x**(2*k+1)/F(2*k+1) for k in range(n)),F(0))
    b=a+(-1)**n*x**(2*n+1)/F(2*n+1)
    return min(a,b),max(a,b)
a,b=atan_bounds(5); c,d=atan_bounds(239)
pi=(down(16*a-4*d),up(16*b-4*c))
assert 3<pi[0]<=pi[1]<4

def sqrt_bounds(n):
    a=isqrt(n*S*S)
    return F(a,S),F(a+1,S)

def exp_bound(x):
    """Outward-rounded Taylor series; x is an exact nonnegative rational <32."""
    assert 0<=x<32
    lo=hi=sl=sh=F(1)
    for k in range(1,181):
        lo=down(lo*x/k); hi=up(hi*x/k)
        sl+=lo; sh+=hi
    tail=up(hi*x/181/(1-x/182))
    return sl,sh+tail

def exp_interval(a,b): return exp_bound(a)[0],exp_bound(b)[1]
def sinh_interval(a,b):
    lo,hi=exp_interval(a,b)
    return (lo-1/lo)/2,(hi-1/hi)/2

elo,ehi=exp_bound(F(1)); dlo,dhi=sinh_interval(*pi)
assert ehi<3

def term(j):
    a,b=sqrt_bounds(2*j-1)
    l,h=sinh_interval(pi[0]*a,pi[1]*b)
    return F(j,factorial(j))*a*l/dhi,F(j,factorial(j))*b*h/dlo

# For j>=20 the ratio of consecutive product-series terms is at most 3/(j+1).
assert F(1,20)+F(2,39)+F(4,6)<1
n=40
bounds=[term(j) for j in range(1,n+1)]
lo=sum(x for x,_ in bounds)/ehi
q=F(3,n+1)
hi=(sum(y for _,y in bounds)+bounds[-1][1]*q/(1-q))/elo
assert F('104.6504738378683') < lo <= hi < F('104.6504738378684')
print('Rigorous S_infinity interval: (104.6504738378683, 104.6504738378684)')
# Finite product identity: evaluate each polynomial in a Poisson(1) random variable
# using its exact integer Bell moments. Independently compare minimal-vertex recurrence.
N=20
bell=[1]
for n in range(1,N+1): bell.append(sum(comb(n-1,k)*bell[k] for k in range(n)))
P=[F(1)]; B={0:F(1)}
for n in range(N):
    f=1-F(n,2)+F(n*(n-1),2)
    nxt=[F(0)]*(len(P)+1)
    for i,x in enumerate(P):
        nxt[i]+=x*(1-1/f); nxt[i+1]+=x/f
    P=nxt
    C=defaultdict(F)
    for m,w in B.items():
        C[m]+=w*(1+F(m-1)/f); C[m+1]+=w/f
    B=C
    assert sum(P[i]*bell[i] for i in range(len(P)))==sum(B.values())
print('20 exact Poisson polynomial / minimal-vertex recurrence cross-checks passed.')
