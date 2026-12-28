#!/usr/bin/env python3
"""Exact finite checks of PBW reorderings in a local quadratic subalgebra,
cylindrical Moyal divergence, and Bessel lower-bound prefactors.
Not a substitute for the general written freeness or PBW proofs."""
from functools import lru_cache
from itertools import product
from collections import defaultdict
from fractions import Fraction
import sympy as S
# A=1/2 int q², C=int qp, B=1/2 int p²:
# {A,C}=2A, {A,B}=C, {C,B}=2B.
br={(1,0):(-2,0),(2,0):(-1,1),(2,1):(-2,2)}
@lru_cache(None)
def normalize(w, reverse=False):
    inv=[i for i in range(len(w)-1) if w[i]>w[i+1]]
    if not inv: return (((w,0),1),)
    k=inv[-1] if reverse else inv[0]
    a,b=w[k:k+2]
    swapped=w[:k]+(b,a)+w[k+2:]
    c,j=br[(a,b)]
    shorter=w[:k]+(j,)+w[k+2:]
    out=defaultdict(int)
    for key,v in normalize(swapped,reverse):out[key]+=v
    for (word,p),v in normalize(shorter,reverse):out[(word,p+1)]+=c*v
    return tuple(sorted((key,v) for key,v in out.items() if v))
total=0
for n in range(8):
    for w in product(range(3),repeat=n):
        assert normalize(w)==normalize(w,True),w
        total+=1
print('PASS',total,'exact PBW first/last reordering comparisons (quadratic local subalgebra)')
# Weyl multiplication of Q_N,P_N: all terms beyond second vanish.
h=S.symbols('h',real=True)
for N in range(1,13):
    q=S.symbols('q:'+str(N)); p=S.symbols('p:'+str(N))
    Q=sum(x*x for x in q)/2; P=sum(x*x for x in p)/2
    c1=sum(S.diff(Q,q[i])*S.diff(P,p[i]) for i in range(N))
    c2=sum(S.diff(Q,q[i],q[j])*S.diff(P,p[i],p[j]) for i in range(N) for j in range(N))
    assert S.expand(c1-sum(q[i]*p[i] for i in range(N)))==0
    assert c2==N
    assert S.expand((S.I*h/2)**2*c2/2 + N*h*h/8)==0
print('PASS 12 exact cylindrical Hessian contraction coefficients: -N*h^2/8')
# Bessel projection prefactor, from q=sqrt(h/2w)(a+a†) and p canonical.
w=S.symbols('w',positive=True); hp=S.symbols('hp',positive=True)
c=S.simplify(hp/S.sqrt(2*hp*w)*S.sqrt(hp/(2*w)))
assert c==hp/(2*w)
assert S.simplify((c/S.sqrt(2))**2)==hp**2/(8*w**2)
print('PASS exact vacuum projection prefactor h^2/(8*w^2)')
