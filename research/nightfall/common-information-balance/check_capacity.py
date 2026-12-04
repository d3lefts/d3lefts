from itertools import product
from collections import Counter
from math import prod
n=0; bip=0; anc=0
for q in (2,3,4,6):
 for m in (2,3,4):
  for a in product(range(q), repeat=m):
   X=list(product(range(q),repeat=m))
   counts=Counter(sum(c*x for c,x in zip(a,z))%q for z in X)
   H=[{c*x%q for x in range(q)} for c in a]; Y=set(counts)
   L=prod(map(len,H))//len(Y)
   fibers=Counter(sum(z)%q for z in product(*H))
   assert set(fibers.values())=={L} and set(fibers)==Y
   for y in Y:
    T={tuple(c*x%q for c,x in zip(a,z)) for z in X if sum(c*x for c,x in zip(a,z))%q==y}
    assert len(T)==L
   n+=1
   if m==2:
    A,B=H; C=A&B
    assert L==len(C)
    ra={s:min((s+l)%q for l in C) for s in A}; rb={t:min((t+l)%q for l in C) for t in B}
    for y in Y:
     assert len({(ra[s],rb[t]) for s in A for t in B if (s+t)%q==y})==1
    for s,t in product(A,B):
     u=(s-ra[s])%q;v=(t-rb[t])%q
     assert u in C and v in C
     pairs={((k+u)%q,(k-v)%q) for k in C}
     expected={(j,k) for j,k in product(C,repeat=2) if (j-k)%q==(u+v)%q}
     assert pairs==expected
     anc+=1
    bip+=1
assert (n,bip,anc)==(2029,65,620)
print(n,bip,anc)
