"""Exact law conditional on the 3,5,17 active / 257,97,241 inactive event."""
from math import lcm,gcd,prod
from collections import Counter
from fractions import Fraction as F
import json
GRP=[[7,13],[37,109,19,73],[31,11,41,61,151],[29,113,43,127],[8191,53,157]]
def ord2(q):
 return next(d for d in range(1,q) if pow(2,d,q)==1)
def masks(G,n,step=4):
 ds=list(map(ord2,G))
 L=lcm(*(d//gcd(d,step) for d in ds))
 assert L % n==0
 law={0:1}
 for q,d in zip(G,ds):
  hit_masks=Counter()
  for a in range(d):
   hit_masks[sum(1<<t for t in range(L) if step*t % d == a)]+=1
  hit_masks[0]+=q-d
  new=Counter()
  for k,w in law.items():
   for v,z in hit_masks.items(): new[k|v]+=w*z
  law=new
 masks_by_c=[sum(1<<j for j in range(c,L,n)) for c in range(n)]
 out=Counter()
 for mask,count in law.items():out[tuple((m&~mask).bit_count() for m in masks_by_c)]+=count
 assert sum(out.values())==prod(G)
 return out
laws=[masks(g,3 if i<3 else 1) for i,g in enumerate(GRP)]
a0=Counter()
for x,w in laws[0].items():
 for y,t in laws[1].items():a0[tuple(u*v for u,v in zip(x,y))]+=w*t
b=Counter()
for x,w in a0.items():
 for y,t in laws[2].items():b[tuple(u*v for u,v in zip(x,y))]+=w*t
a=Counter()
for (x,),w in laws[3].items():
 for (y,),t in laws[4].items():a[x*y]+=w*t
G4=[17,257,97,241]
last=masks(G4,6)
bx=Counter()
for p,w in b.items():
 for q,v in last.items():
  s0=sum(p[c]*q[c if not c%2 else c+3] for c in range(3))
  s1=sum(p[c]*q[c+3 if not c%2 else c] for c in range(3))
  bx[tuple(sorted((s0,s1)))]+=w*v
profile=Counter()
for (x,y),w in bx.items():
 for z,t in a.items():profile[(x*z,y*z)]+=w*t
M=prod(q for G in GRP+[G4] for q in G)
assert sum(profile.values())==M and max(map(sum,profile))==16380
prob=F(4,15)
print('base event',prob,'law sizes',[len(l) for l in laws],len(last),'B pairs',len(bx),'profile bins',len(profile))
assert len(last)>1
json.dump([str(prob),str(M),[(x,y,w) for (x,y),w in sorted(profile.items()) if x<y]],open('event2.json','w'))
