# Extracted verbatim from research/nightfall/2026-12-09-branch-magic/manuscript/verify_all.py (commit 1579c20).
"""Exact rational replay of the inherited K5 example. General frontier and noise bounds are analytic."""
from fractions import Fraction as F
from itertools import combinations
edges=list(combinations(range(1,6),2))
def branch(e,p):
 i,j=e
 a=F(j**p-i**p,j-i); return a, i**p-a*i
expected={2:{F(7,3),F(5,2),F(3),F(7,2),F(11,3)},3:{F(29,13),F(12,5),F(25,9),F(24,7),F(25,7)}}
sets={}
for p in (2,3):
 Z=set(); collisions=[]
 for e,f in combinations(edges,2):
  a,b=branch(e,p); c,d=branch(f,p)
  if a==c:
   assert b!=d
   continue
  y=(d-b)/(a-c)
  if e[0]<y<e[1] and f[0]<y<f[1]:
   Z.add(y);collisions.append((e,f,str(y)))
 for e in edges:
  a,b=branch(e,p)
  for v in range(1,6):
   if e[0]<v<e[1]:assert a*v+b!=v**p
 assert Z==expected[p]
 sets[p]=Z
 print('power',p,'exact collision list',collisions)
assert not sets[2]&sets[3]
print('PASS: all 45 edge pairs per readout and all vertex/interior comparisons; disjoint collision sets')
