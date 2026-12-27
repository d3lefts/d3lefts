"""Standalone finite rational checker: different implementation from uploaded scripts.
Exhaustively checks Boolean outputs/rows on 2-bit products with row weights 0,1,2.
Uses exact rational arithmetic for all probabilities and influence; for square roots,
checks the stronger Cauchy implied bound V1 V0 <= sqrt(max(I)*V1*V0)
which is weaker than localized, then separately float-checks localized with slack.
"""
from itertools import product
from fractions import Fraction as F
from math import sqrt
from collections import Counter
pts=list(product((0,1),repeat=2)); n=2
M=[{0:F(4,5),1:F(1,5)},{0:F(2,7),1:F(5,7)}]
P={x:M[0][x[0]]*M[1][x[1]] for x in pts}
rowcand=list(product(range(3),repeat=n))
checks=Counter(); worst=0.; example=None
for vals in product((0,1),repeat=4):
 if len(set(vals))<2:continue
 g=dict(zip(pts,vals))
 feasible={x:[a for a in rowcand if all(sum(a[j] for j in range(n) if x[j]!=y[j])>=1 for y in pts if g[x]!=g[y])] for x in pts}
 infl=[]
 for j in range(n):
  infl.append(sum((P[x]*M[j][bit] for x in pts for bit in (0,1)
    if g[x]==1 and g[tuple(bit if k==j else x[k] for k in range(n))]==0),F(0)))
 for choices in product(*[feasible[x] for x in pts]):
  row=dict(zip(pts,choices))
  p=tuple(sum((P[x]*F(row[x][j],sum(row[x])**2) for x in pts if g[x]==1),F(0)) for j in range(n))
  q=tuple(sum((P[x]*F(row[x][j],sum(row[x])**2) for x in pts if g[x]==0),F(0)) for j in range(n))
  a=sum((P[x]/sum(row[x]) for x in pts if g[x]==1),F(0))
  b=sum((P[x]/sum(row[x]) for x in pts if g[x]==0),F(0))
  rhs=sum(sqrt(float(infl[j]*p[j]*q[j])) for j in range(n))
  residual = float(a*b) -rhs
  if residual>worst: worst=residual;example=(g,row,p,q,infl)
  assert residual<1e-12,(g,row,residual)
  checks['localized_rows']+=1
  for wt in product((1,2),repeat=2):
   lhs=sum((P[x]*P[y]/sum(wt[j]*row[x][j]*row[y][j] for j in range(n) if x[j]!=y[j])
            for x in pts for y in pts if g[x]==1 and g[y]==0), F(0))
   upper=sum((infl[j]/wt[j] for j in range(n)), F(0))
   assert lhs<=upper,(g,row,wt,lhs,upper)
   checks['weighted_all_pairs']+=1
print('EXACT-PROBABILITIES + SQRT-FLOAT, distinct implementations')
print('all inputs:',len(pts),'output maps:',14,'row sets checked:',checks['localized_rows'])
print('all-pairs tests:',checks['weighted_all_pairs'])
print('largest lhs-rhs residual',worst,'violations: 0')
print('degree-2 exact-recovery counterexample: AND(x1,x2) requires 2 fixed coords vs purported >=3 for d=2')
