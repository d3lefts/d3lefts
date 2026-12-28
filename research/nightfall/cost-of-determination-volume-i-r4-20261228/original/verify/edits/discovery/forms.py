from itertools import combinations_with_replacement as ms, product
from functools import lru_cache
from collections import Counter,defaultdict
import sys
n=7
def mulmon(i,j):return tuple(sorted(i+j))
@lru_cache(None)
def delta(b,l):
 if b==1:return {((l,),()):1}
 v=Counter()
 for i,j in product(range(n),repeat=2):
  a=i+j+1-l
  r=(i>=l)+(j>=l)-1
  if r==0 or a<0 or a>n:continue
  for (k,m),t in delta(b-1,i).items():
   v[mulmon(k,(j,)),mulmon(m,(n-a,) if a<n else ())]+=r*t
 return {k:w for k,w in v.items()if w}
def tensors(d,cap=2):
 # Clean slots 0,1,2 have multiplicity at most d-3
 def allowed(inds):return all(inds.count(i)<=d-3 for i in range(3))
 for b in [cap+1] if cap<d else []:
  for i in range(n):
   for h in ms(range(n),d-b):
    v={(mulmon(k,h),m):t for (k,m),t in delta(b,i).items() if allowed(k+h)}
    if v:yield ('cap',i,*h),v
 for b in range(2,min(cap,d-1)+1):
  for c in range(1,min(d-b,b)+1):
   l=d-b-c
   for s in range(3 if l else 1):
    for i in range(n):
     for j in range(i if b==c else 0,n):
      v=Counter()
      for (k,m),t in delta(b,i).items():
       for (h,w),z in delta(c,j).items():
        v[mulmon(k+(s,)*l,h),mulmon(m,w)]+=t*z
      v={a:z for a,z in v.items() if z and allowed(a[0])}
      if v:yield (b,c,s,i,j),v
@lru_cache(None)
def parts(n,k=7):
 if n==0:return [()]
 return [p+(a,) for a in range(1,min(n,k)+1) for p in parts(n-a,a)]
def allkeys(d,wt):
 return [(I,p) for I in ms(range(n),d) if all(I.count(s)<=d-3 for s in range(3)) for p in parts(sum(I)-wt)]
def write(d,cap,wt,out,cut=999):
 keys=sorted(allkeys(d,wt),key=lambda ip:(-sum(ip[0]),ip[0],ip[1]))
 pos={k:i for i,k in enumerate(keys)}
 targets=[x for x,_ in keys if sum(x)==wt and max(x)<=2]
 with open(out,'w') as f:
  print(len(keys),len(targets),file=f)
  for a,t in enumerate(targets):print(2,pos[t,()],1,len(keys)+a,-1,file=f)
  for idx,r in tensors(d,cap):
   td=sum(sum(v)for v in next(iter(r)))
   if td<wt or td>cut:continue
   w=defaultdict(list)
   for (k,m),t in r.items():
    assert sum(k)+sum(m)==td
    for p in parts(sum(k)-wt):
     w[mulmon(p,m)].extend((pos[k,p],t))
   for v in w.values():print(len(v)//2,*v,file=f)
 print(d,cap,wt,len(keys),targets)
 return keys,targets
if __name__=='__main__':write(*map(int,sys.argv[1:4]),sys.argv[4])
