from itertools import product,combinations
from collections import Counter
import time
for sizes in [(5,3,3),(4,4,3)]:
 start=time.time(); first=tuple(v for v,n in enumerate(sizes) for _ in range(n))
 blocks=[list(x for x in product(range(3),repeat=n) if len(set(x))==3) for n in sizes[:2]]
 cols=[a+b+(0,1,2) for a in blocks[0] for b in blocks[1] if sorted(Counter(a+b+(0,1,2)).values()) in ([3,3,5],[3,4,4])]
 print(sizes,'candidates',len(cols),flush=True)
 def pair_mask(a,b):
  h=Counter(zip(a,b))
  if len(h)!=9:return None
  return sum(1<<i for i,p in enumerate(zip(a,b)) if h[p]==1)
 masks=[{} for c in cols];adj=[0]*len(cols)
 firstm=[pair_mask(first,c) for c in cols]
 for i,j in combinations(range(len(cols)),2):
  m=pair_mask(cols[i],cols[j])
  if m is not None:
   adj[i]|=1<<j;adj[j]|=1<<i;masks[i][j]=m;masks[j][i]=m
 print('edges',sum(x.bit_count() for x in adj)//2,flush=True)
 canonical=[i for i,c in enumerate(cols) if tuple(sorted(c[:sizes[0]]))==c[:sizes[0]] and tuple(sorted(c[sizes[0]:-3]))==c[sizes[0]:-3]]
 def bits(n):
  while n:
   t=n&-n;yield t.bit_length()-1;n-=t
 dist=Counter(); covers=Counter(); cnt=0; missed=[]
 for a in canonical:
  for b in bits(adj[a]):
   for c in bits(adj[a]&adj[b]&~((1<<(b+1))-1)):
    for d in bits(adj[a]&adj[b]&adj[c]&~((1<<(c+1))-1)):
     inds=[a,b,c,d]; mask=0
     for i in inds:mask|=firstm[i]
     for i,j in combinations(inds,2):mask|=masks[i][j]
     n=mask.bit_count();dist[n]+=1;cnt+=1
     array=list(zip(first,*(cols[i] for i in inds))); assert len(set(array))==11
     tests=set()
     for i,j in combinations(range(5),2):
      for x,y in product(range(3),repeat=2):
       tests.add(sum(1<<r for r,row in enumerate(array) if row[i]==x and row[j]==y))
     # Exact set-cover recursion over remaining bits, branching on one uncovered point.
     from functools import lru_cache
     bypoint=[[v for v in tests if v>>i&1] for i in range(11)]
     @lru_cache(None)
     def solve(u):
      if not u:return 0
      bit=(u&-u).bit_length()-1
      return 1+min(solve(u&~v) for v in bypoint[bit])
     covers[solve((1<<11)-1)]+=1
     if n<10 and len(missed)<20:
      missed.append([list(x) for x in zip(first,*(cols[i] for i in inds))])
 print('DONE',sizes,'canonical',len(canonical),'arrays',cnt,'singleton histogram',dict(sorted(dist.items())),'minimum cover histogram',dict(sorted(covers.items())),'seconds',time.time()-start,flush=True)
 assert not missed
 assert all(k<=8 for k in covers)
