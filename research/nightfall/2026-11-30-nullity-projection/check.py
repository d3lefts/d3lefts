"""Exact finite audit for nullity projection and tensor multiplicity, 2026-11-30.
No external deps. Not an independent proof review or general theorem verifier.
"""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import combinations, product
from functools import reduce
from operator import xor
from random import Random
from math import comb

SEED=261130

def sx(rows,S): return reduce(xor,(rows[i] for i in S),0)
def subs(S):
    for k in range(len(S)+1): yield from combinations(S,k)
def rank(vs):
    piv={}
    for v in vs:
        while v:
            j=v.bit_length()-1
            if j not in piv: piv[j]=v; break
            v ^= piv[j]
    return len(piv)
def sign(s,v): return (-1)**((s&v).bit_count()%2)
def ev(P,x): return sum(a*prod1(x[i] for i in S) for S,a in P.items())
def prod1(xs):
    a=1
    for x in xs: a*=x
    return a

def apply(rows,P,j):
    R=defaultdict(F); den=2**j-1
    for S,a in P.items():
        R[S]+=a
        for T in subs(S):
            if T!=S and sx(rows,T)==sx(rows,S):
                R[S]-=a/den;R[T]+=a/den
    return {S:a for S,a in R.items() if a}
def proj(rows,P,d):
    for j in range(d,0,-1): P=apply(rows,P,j)
    return P

def check_projection():
    rng=Random(SEED); count=0; evaluations=0; stages=0
    for n in range(1,9):
      # Allow zero and repeated rows, stronger than tensor source assumptions.
      for _ in range(25):
        rows=[rng.randrange(8) for i in range(n)]
        d=min(n,5)
        for S in subs(tuple(range(n))):
          if len(S)>d: continue
          P={S:F(1)}
          for j in range(d,0,-1):
            P=apply(rows,P,j)
            assert all(a>0 and len(T)-rank(rows[i] for i in T)<j for T,a in P.items())
            assert sum(P.values())==1
            stages+=1
          assert all(set(T)<=set(S) and sx(rows,T)==sx(rows,S) and rank(rows[i] for i in T)==len(T) for T in P)
          assert proj(rows,P,d)==P
          count+=1
        # Independently evaluate original averaging operators on full sign cube.
        P={S:F(rng.randrange(-4,5)) for S in subs(tuple(range(n))) if len(S)<=d}
        P={S:a for S,a in P.items() if a}
        G=proj(rows,P,d)
        ys=[tuple(sign(s,v) for v in rows) for s in range(8)]
        for x in ys:
            assert ev(P,x)==ev(G,x); evaluations+=1
        for x in list(product((-1,1),repeat=n))[:min(12,2**n)]:
            a=sum(ev(P,tuple(y[i]+x[i] for i in range(n))) for y in ys)/8
            b=sum(ev(P,tuple(x[i]*(1+y[i]) for i in range(n))) for y in ys)/8
            assert ev(apply(rows,P,1),x)==ev(P,x)+a-b
            evaluations+=1
    print('projection monomials',count,'stage checks',stages,'direct evaluations',evaluations)

def tensor(t,q=2):
    v=1; size=1
    for a in t:
        v=reduce(xor,(v<<(i*size) for i in range(q) if a>>i&1),0)
        size*=q
    return v
def varying(tups):
    return {i for i in range(len(tups[0])) if len({t[i] for t in tups})>1}

def check_circuits():
    circuit_n=split_n=0
    for L,maxsize in [(1,3),(2,7),(3,5)]:
        ts=list(product(range(1,4),repeat=L)); vs=[tensor(t) for t in ts]
        for n in range(3,min(maxsize,len(ts))+1):
          for C in combinations(range(len(ts)),n):
            if sx(vs,C) or rank(vs[i] for i in C)!=n-1: continue
            J=varying([ts[i] for i in C]); circuit_n+=1
            for s in range(1,n):
              for B in combinations(C,s):
                Fset=varying([ts[i] for i in B]); assert len(J-Fset)<=n-s-1
                split_n+=1
    # Independent construction test for lower bound; distinct active-site sets,
    # exact row ranks and XOR, including degrees > 4.
    lower_n=0
    for L in range(1,9):
      for d in range(1,L+2):
        seen=set()
        for J in combinations(range(L),d-1):
          S=[(1,)*L]
          for j in J:
            t=S.pop(0); b=list(t); c=list(t); b[j]=2;c[j]=3
            S.extend([tuple(b),tuple(c)])
          vals=[tensor(t) for t in S]
          assert len(S)==rank(vals)==d and reduce(xor,vals,0)==tensor((1,)*L)
          if d>1: assert varying(S)==set(J)
          assert tuple(sorted(S)) not in seen;seen.add(tuple(sorted(S)));lower_n+=1
        assert len(seen)==comb(L,d-1)
    print('exhaustive small circuits',circuit_n,'reference splits',split_n,'lower constructions',lower_n)

if __name__=='__main__':
    check_projection();check_circuits()
    print('PASS')
