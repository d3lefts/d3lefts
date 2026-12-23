"""Second check: direct residue assignments for the base; independent exact tent integral."""
from array import array
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd, lcm, prod
from bisect import bisect_right
import json,sys
@lru_cache(None)
def ord2(q):
 return next(d for d in range(1,q) if pow(2,d,q)==1)
def law(qs,n):
 ds=tuple(ord2(q) for q in qs)
 length=lcm(*(d//gcd(d,4) for d in ds))
 hs=[]
 for q,d in zip(qs,ds):
  hits=tuple(sorted(set((4*i)%d for i in range(length))))
  hs.append([(None,q-len(hits))]+[(x,1) for x in hits])
 out=Counter()
 for rv in product(*hs):
  phases,counts=zip(*rv)
  vec=[0]*n
  for i in range(length):
   if all(x is None or (4*i)%d!=x for x,d in zip(phases,ds)):
    vec[i%n]+=1
  out[tuple(vec)]+=prod(counts)
 assert sum(out.values())==prod(qs)
 return out
groups=[[7,13],[37,109,19,73],[31,11,41,61,151],[17,257,97,241],[29,113,43,127],[8191,53,157]]
nside=(3,3,3,6,1,1)
abc=Counter()
for h in product(*(law(g,3).items() for g in groups[:3])):
 v,w=zip(*h)
 abc[tuple(prod(u) for u in zip(*v))]+=prod(w)
base=Counter()
last=law(groups[3],6)
extra=Counter()
for ((u,),a),((v,),b) in product(law(groups[4],1).items(),law(groups[5],1).items()):
 extra[u*v]+=a*b
for (u,m),(v,n) in product(abc.items(),last.items()):
 sums=[sum(v[i]*u[i%3] for i in range(j,6,2)) for j in [0,1]]
 l,h=sorted(sums)
 if l<h:
  for factor,w in extra.items():
   base[l*factor,h*factor]+=m*n*w
p,M,got=json.load(open('event2.json'))
assert p=='4/15' and int(M)==prod(q for group in groups for q in group)
assert [(a,b,w) for (a,b),w in sorted(base.items())]==[tuple(r) for r in got]
print('Independent base law agrees on every nonzero-contrast bin:',len(base))

S=3*(1<<60)
ylo=[];yhi=[];Z=[]
w=[0]; pl=[0]; ph=[0]
with open('bins.tsv') as f:
 for line in f:
  kind,l,h,q=line.split(); l,h,q=map(int,(l,h,q))
  assert q>0 and l>=0 and h>=0
  if kind=='Y':
   assert l<=h and (not ylo or (l<=ylo[-1] and h<=yhi[-1]))
   ylo.append(l);yhi.append(h)
   w.append(w[-1]+q);pl.append(pl[-1]+q*l);ph.append(ph[-1]+q*h)
  else:
   assert kind=='Z'
   Z.append((l,h,q))
assert w[-1]<=1<<60 and sum(z[2] for z in Z)<=1<<60
n=len(ylo)
gylo=[-j for j in ylo];gyhi=[-j for j in yhi]
s=0
# Breakpoints are independently obtained from clipped positive parts.
# For f=l*ylo-S and g=S-h*yhi, min(f_+,g_+)=(f_++g_+-(f_+-g_+)_+-(g_+-f_+)_+)/2.
# Use min's increasing/decreasing branch before clipping, then subtract
# each branch's negative part on its own (not via the intersection endpoints).
for l,h,q in Z:
 if not l:continue
 # On the early side y is larger and S-h*yhi is the smaller un-clipped branch.
 v=bisect_right(range(n),-2*S,key=lambda i:-(l*ylo[i]+h*yhi[i]))
 b=min(v,bisect_right(gyhi,-((S+h-1)//h)) if h else 0)
 if not h:b=0
 early=S*(w[v]-w[b])-h*(ph[v]-ph[b])
 e=max(v,bisect_right(gylo,-(S//l+1)))
 # Count ylo >= floor(S/l)+1, which gives a positive late branch.
 late=l*(pl[e]-pl[v])-S*(w[e]-w[v])
 assert early>=0 and late>=0
 s+=q*(early+late)
assert str(s)==open('gap2.out').readline().strip()
print('Independent integer tent sum agrees:',s)
