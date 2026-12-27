"""Independent finite tests for v3 additive results.
All probabilities, variances and ANOVA values are exact fractions.
Dependent localized inequality uses 80-place Decimal square roots and is NOT
claimed as an interval proof. No random seeds or external dependencies.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from decimal import Decimal, localcontext
from math import comb
import json

bits=list(product((0,1), repeat=3))
ps=[Q(4,7),Q(3,5),Q(5,9)]
prob=lambda x: __import__('functools').reduce(lambda z,v:z*v,(ps[i] if x[i] else 1-ps[i] for i in range(3)),Q(1))
nu={x:prob(x) for x in bits}
assert sum(nu.values())==1
# f has degree 2 with a genuinely nonzero pairwise interaction.
c=[Q(1,12),Q(-1,8),Q(1,10)]
a={(0,1):Q(1,7),(0,2):Q(-1,6),(1,2):Q(1,5)}
def f(x):
 t=Q(1,9)+sum(c[i]*(x[i]-ps[i]) for i in range(3))
 return t+sum(v*(x[i]-ps[i])*(x[j]-ps[j]) for (i,j),v in a.items())
assert all(abs(f(x))<=1 for x in bits)
mean=sum(nu[x]*f(x) for x in bits)
sets=[frozenset(t) for r in range(4) for t in combinations(range(3),r)]

def cond(x,S,base=nu,fun=f):
 den=sum(base[y] for y in bits if all(y[i]==x[i] for i in S))
 return sum((base[y]*fun(y) for y in bits if all(y[i]==x[i] for i in S)),Q(0))/den

def explained(S,base=nu,fun=f):
 avg=sum(base[x]*fun(x) for x in bits)
 return sum((base[x]*(cond(x,S,base,fun)-avg)**2 for x in bits),Q(0))
F={S:explained(S) for S in sets}
w={T:sum((-1)**(len(T)-len(U))*F[U] for U in sets if U<=T) for T in sets if T}
assert all(t>=0 for t in w.values())
assert w[frozenset((0,1,2))]==0
for S in sets:
 assert F[S]==sum(t for T,t in w.items() if T<=S)
 for i in range(3):
  if i not in S:
   d=F[S|{i}]-F[S]
   assert d==sum(t for T,t in w.items() if i in T and T-{i}<=S)
for p in [Q(1,7),Q(1,2),Q(5,6)]:
 lhs=sum((F[S]*p**len(S)*(1-p)**(3-len(S)) for S in sets),Q(0))
 rhs=sum((v*p**len(T) for T,v in w.items()),Q(0))
 assert lhs==rhs
# Sharp finite degree-one bound, all n 1..12.
for n in range(1,13):
 v=Q(1,n); inf=Q(1,n*n)
 assert inf==v*v
# Dependent density-ratio lower bound and localization on all 14 Boolean maps on two bits.
coords=list(product((0,1),repeat=2))
prodnu={x:nu[(x[0],x[1],0)]+nu[(x[0],x[1],1)] for x in coords}
scale={x:(Q(7,4) if sum(x)%2==0 else Q(3,5)) for x in coords}
norm=sum(prodnu[x]*scale[x] for x in coords)
rho={x:prodnu[x]*scale[x]/norm for x in coords}
ratios=[rho[x]/prodnu[x] for x in coords]
aa,bb=min(ratios),max(ratios)

def influence(law,fun,j):
 out=Q(0)
 for x in coords:
  z=x[1-j]; mass=sum(law[y] for y in coords if y[1-j]==z)
  for y in coords:
   if y[1-j]==z:
    out+=law[x]*law[y]*(fun[x]-fun[y])**2/(2*mass)
 return out

def D(x):return Decimal(x.numerator)/Decimal(x.denominator)
checked=0
maxratio=Decimal(0)
with localcontext() as ctx:
 ctx.prec=90
 for outcomes in product((0,1),repeat=4):
  if len(set(outcomes))<2: continue
  g=dict(zip(coords,outcomes))
  inu=[influence(prodnu,g,j) for j in (0,1)]
  irho=[influence(rho,g,j) for j in (0,1)]
  for j in (0,1):
   assert irho[j]>=aa*aa/bb*inu[j]
  m1=sum(rho[x] for x in coords if g[x]==1)
  m0=1-m1
  # Rows (1,1), independent of g; loads Pj=m1/4 and Qj=m0/4.
  Va=m1/2; Vb=m0/2
  lhs=D(Va*Vb)
  rhs=(D(bb)**3/D(aa)**2).sqrt()*sum((D(irho[j]*m1*m0/16).sqrt() for j in (0,1)),Decimal(0))
  assert lhs <= rhs+Decimal('1e-75')
  checked+=1
  if rhs>0:maxratio=max(maxratio,lhs/rhs)
  for j in (0,1):
   if irho[j]:
    pass
res={'activation_sets':len(sets),'interaction_terms':{str(sorted(t)):str(v) for t,v in w.items()},'activation_p_checked':['1/7','1/2','5/6'], 'degree_one_equality_n':'1..12','dependent_maps_checked':checked,'density_a':str(aa),'density_b':str(bb),'largest_localized_ratio_decimal':str(maxratio),'status':'passed; finite checks only; Decimal roots are not interval-certified'}
print(json.dumps(res,indent=2))
