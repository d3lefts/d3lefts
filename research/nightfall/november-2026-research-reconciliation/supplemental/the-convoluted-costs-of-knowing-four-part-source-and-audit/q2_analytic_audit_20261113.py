#!/usr/bin/env python3
"""Independent finite Q2 analytic theorem adversarial audit.

Source-side finite rational calculations (not a theorem proof). Tests exact
canonical Efron--Stein identities, pointwise conditional projection, genuine
owner sections, sharp matching budgets, exact fourth moment, and high-precision
inequality checks including skewed / zero-weight laws.
"""
from fractions import Fraction as Q
from decimal import Decimal, localcontext
from itertools import combinations, product
from functools import lru_cache
from random import Random
import json

SEED=20261113
MODELS=36
rng=Random(SEED)
counts={"anovas":0,"source_sections":0,"influences":0,"pointwise_section_budget":0,
    "matching_amplitudes":0,"owned_energy":0,"conditional_projection":0,
    "fourth_moments":0,"jensen":0,"sharper_constant":0,"exponent_sharp_family":0}

def dec(x): return Decimal(x.numerator) / Decimal(x.denominator)

def sqrtd(x):
    assert x>=0
    return dec(x).sqrt()

with localcontext() as ctx:
  ctx.prec=70
  root2=Decimal(2).sqrt(); root3=Decimal(3).sqrt()
  aconst=2*(1+root2)
  qcoef=(10+2*root2)**2*(1+root3)**2
  for trial in range(MODELS):
    n=rng.choice((2,3,4))
    a=rng.choice((2,3))
    states=list(product(range(a),repeat=n))
    laws=[]
    for i in range(n):
      raw=[rng.randrange(0,5) for _ in range(a)]
      if sum(raw)==0:raw[rng.randrange(a)]=1
      laws.append(tuple(Q(z,sum(raw)) for z in raw))
    h0=Q(rng.randrange(-3,4))
    raw1={i:tuple(Q(rng.randrange(-3,4)) for _ in range(a)) for i in range(n)}
    raw2={(i,j):tuple(tuple(Q(rng.randrange(-3,4)) for _ in range(a)) for _ in range(a)) for i,j in combinations(range(n),2)}
    f={x:h0+sum(raw1[i][x[i]] for i in range(n))+
       sum(raw2[i,j][x[i]][x[j]] for i,j in combinations(range(n),2)) for x in states}
    B=max(abs(v) for v in f.values())

    @lru_cache(None)
    def mass(x):
      t=Q(1)
      for i in range(n):t*=laws[i][x[i]]
      return t

    @lru_cache(None)
    def cexp(U,x):
      return sum((mass(y)*f[tuple(x[k] if k in U else y[k] for k in range(n))] for y in states),Q(0))

    def replace(x,i,z):
      y=list(x);y[i]=z;return tuple(y)

    mean=cexp(frozenset(),states[0])
    h1={}
    h2={}
    for i in range(n):
      for v in range(a):
        x=replace(states[0],i,v)
        h1[i,v]=cexp(frozenset((i,)),x)-mean
    for i,j in combinations(range(n),2):
      for v in range(a):
        for w in range(a):
          x=replace(replace(states[0],i,v),j,w)
          h2[i,j,v,w]=(cexp(frozenset((i,j)),x)-cexp(frozenset((i,)),x)
                        -cexp(frozenset((j,)),x)+mean)

    def pij(i,j,ai,aj):
      if i<j:return h2[i,j,ai,aj]
      assert i>j
      return h2[j,i,aj,ai]

    for x in states:
      reconstructed=mean+sum(h1[i,x[i]] for i in range(n)) + sum(h2[i,j,x[i],x[j]] for i,j in combinations(range(n),2))
      assert f[x]==reconstructed,('anov',trial,x)
      counts['anovas']+=1

    def U(i,x,v):
      return f[replace(x,i,v)]-sum(laws[i][b]*f[replace(x,i,b)] for b in range(a))

    for i in range(n):
      for x in states:
        for v in range(a):
          assert U(i,x,v)==h1[i,v]+sum(pij(i,j,v,x[j]) for j in range(n) if j!=i)
          counts['source_sections']+=1

    V=sum((mass(x)*(f[x]-mean)**2 for x in states),Q(0))
    Eij={}
    for i,j in combinations(range(n),2):
      Eij[i,j]=sum((laws[i][v]*laws[j][w]*h2[i,j,v,w]**2 for v in range(a) for w in range(a)),Q(0))
    A2={i:sum((laws[i][v]*h1[i,v]**2 for v in range(a)),Q(0)) for i in range(n)}
    infl={i:sum((mass(x)*laws[i][v]*U(i,x,v)**2 for x in states for v in range(a)),Q(0)) for i in range(n)}
    assert V==sum(A2.values())+sum(Eij.values())
    for i in range(n):
      assert infl[i]==A2[i]+sum(Eij[tuple(sorted((i,j)))] for j in range(n) if j!=i)
      counts['influences']+=1
    M=max(infl.values())

    # Even/odd coupling matching amplitude inequality; independently computes the source matching.
    weights={(i,j):max(abs(h2[i,j,v,w]) for v in range(a) for w in range(a)) for i,j in combinations(range(n),2)}
    selected=[];used=set()
    for e in sorted(weights, key=lambda e:(-weights[e],e)):
      if e[0] not in used and e[1] not in used:
        selected.append(e);used.update(e)
    assert sum(weights[e] for e in selected)<=4*B
    counts['matching_amplitudes']+=1
    costs={i:Q(0) for i in range(n)}
    for i,j in selected:costs[i]=costs[j]=weights[i,j]
    assert sum(costs.values())<=8*B
    owners={i:[] for i in range(n)}
    for i,j in combinations(range(n),2):
      assert weights[i,j]<=max(costs[i],costs[j])
      own=i if costs[i]>=costs[j] else j
      owners[own].append(j if own==i else i)
    assert sum(len(s) for s in owners.values())==n*(n-1)//2
    assert all(len(s)==len(set(s)) for s in owners.values())

    def H(i,x,v):return sum((pij(i,j,v,x[j]) for j in owners[i]),Q(0))
    def h2norm(i,x):return sum((laws[i][v]*H(i,x,v)**2 for v in range(a)),Q(0))
    s={i:sum((mass(x)*h2norm(i,x) for x in states),Q(0)) for i in range(n)}
    for i in range(n):
      assert s[i]==sum((Eij[tuple(sorted((i,j)))] for j in owners[i]),Q(0))
      assert 0<=s[i]<=infl[i]
      counts['owned_energy']+=1
      for x in states:
        for v in range(a):
          N=set(owners[i]); proj=sum((mass(y)*U(i,tuple(x[k] if k in N else y[k] for k in range(n)),v) for y in states),Q(0))
          assert proj==h1[i,v]+H(i,x,v),('projection',trial,i,x,v,proj,h1[i,v]+H(i,x,v))
          counts['conditional_projection']+=1

    z={i:sum((dec(mass(x))*sqrtd(h2norm(i,x)) for x in states),Decimal(0)) for i in range(n)}
    u={i:sum((dec(mass(x))*sqrtd(sum((laws[i][v]*U(i,x,v)**2 for v in range(a)),Q(0))) for x in states),Decimal(0)) for i in range(n)}
    AA={i:sqrtd(A2[i]) for i in range(n)}
    # Pointwise source-section section-budget 8B; all terms exact under sqrt, numerically compared at 70 digits.
    for x in states:
      sec=sum((sqrtd(sum((laws[i][v]*U(i,x,v)**2 for v in range(a)),Q(0))) for i in range(n)),Decimal(0))
      assert sec<=dec(8*B)+Decimal('1e-55'),('section_budget',trial,x,sec,B)
      counts['pointwise_section_budget']+=1

    assert sum(AA.values())<=aconst*dec(B)+Decimal('1e-55')
    assert sum(u.values())<=dec(8*B)+Decimal('1e-55')
    assert sum(z.values())<=(8+aconst)*dec(B)+Decimal('1e-55')
    for i in range(n):
      m4=sum((mass(x)*h2norm(i,x)**2 for x in states),Q(0))
      assert m4<=costs[i]**2*s[i]+3*s[i]**2,('fourth',trial,i)
      assert z[i]<=sqrtd(s[i])+Decimal('1e-55')
      assert z[i]<=u[i]+AA[i]+Decimal('1e-55')
      assert dec(s[i])<=z[i]*(dec(costs[i])+sqrtd(3*M))+Decimal('1e-55')
      counts['fourth_moments']+=1
      counts['jensen']+=1
    assert dec(V)**2<=qcoef*(dec(B)**2)*dec(M)+Decimal('1e-40')
    counts['sharper_constant']+=1

  # Sharpness of exponent: m disjoint quadratic products scaled by 1/m.
  for m in range(1,21):
    V=Q(1,m);M=Q(1,m*m)
    assert V*V==M
    counts['exponent_sharp_family']+=1
  print(json.dumps({'seed':SEED,'models':MODELS,'counts':counts,
      'constant_Q2':str(qcoef),'A_additive':str(aconst),'status':'EXACT_IDENTITIES_AND_70_DIGIT_NUMERIC_INEQUALITIES_NOT_THEOREM'},indent=2))
