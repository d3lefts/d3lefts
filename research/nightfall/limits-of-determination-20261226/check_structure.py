from itertools import product,combinations
from collections import Counter
from fractions import Fraction as F
import json
# Evaluation representation of parity tensor codes, constructed from scratch.
def rows(L):
 ans=[]
 for x in product(range(3),repeat=L):
  a=0
  for j,s in enumerate(product(range(2),repeat=L)):
   if all(i==2 or i==k for i,k in zip(x,s)):a|=1<<j
  ans.append(a)
 return ans

def rank2(xs):
 basis={}
 for x in xs:
  while x:
   j=x.bit_length()-1
   if j in basis:x^=basis[j]
   else:basis[j]=x;break
 return len(basis)
results=[]
for L in [2,3,4]:
 a=rows(L);sites=list(product(range(3),repeat=L));n=len(a);dim=2**L
 assert rank2(a)==dim
 weights=[]; support=[]
 for z in range(1,1<<dim):
  mask=sum(1<<i for i,x in enumerate(a) if (x&z).bit_count()%2)
  weights.append(mask.bit_count());support.append(mask)
 assert min(weights)==2**L and max(weights)==2*3**(L-1)
 info=sum(rank2(x for i,x in enumerate(a) if mask>>i&1)==dim for mask in support)
 assert info==len(support)
 triples=0
 for i,j,k in combinations(range(n),3):
  dep=(a[i]^a[j]^a[k])==0
  line=sum(len({sites[i][t],sites[j][t],sites[k][t]})>1 for t in range(L))==1
  assert dep==line; triples+=1
 # explicit integer Gram via 3 centered simplex vectors; rank real via rational elimination
 basis=[]
 for s in sites[1:]:
  v=[F(int(i==x)-int(i==y)) for x,y in zip(s,sites[0]) for i in range(3)]
  for j,b in basis:
   c=v[j];v=[t-c*u for t,u in zip(v,b)]
  if any(v):
   j=next(i for i,t in enumerate(v) if t);basis.append((j,[x/v[j] for x in v]))
 assert len(basis)==2*L
 results.append(dict(L=L,sites=n,nonzero_codewords=len(weights),min_weight=min(weights),max_weight=max(weights),information_sets=info,triple_checks=triples,embedding_dimension=len(basis)))
# Product phases: F=(a+ib)/(a-ib) realizes visibility |a|/sqrt(a²+b²), zero iff a=0 and unit iff b=0.
phase=0
for m in range(1,7):
 for z in product(range(3),repeat=m):
  # 0 = zero, 1 = partial, 2 = unit
  v=sorted([F(0),F(3,5),F(1)][i] for i in z)
  curve=[__import__('functools').reduce(lambda x,y:x*y,v[k:],F(1)) for k in range(m+1)]
  assert next(k for k,x in enumerate(curve) if x>0)==z.count(0)
  assert next(k for k,x in enumerate(curve) if x==1)==m-z.count(2)
  phase+=1
print(json.dumps({'tensor_codes':results,'phase_threshold_profiles':phase,'result':'PASS'},indent=2))
