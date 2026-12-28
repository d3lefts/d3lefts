from packs import *
from math import gcd
from pathlib import Path
import sys,contextlib
def extract(d,w,m,deg=40):
 Y=data(d,w,deg)
 assert Y
 pos=0
 v={(l,k): int((x*m+500001)%1000003)-500001 for ((l,k),a),x in Y.items() if a==pos}
 assert len([l for l,k in v if max(l)<3])==1
 target=next(l for l,k in v if max(l)<3)
 assert v[target,()]==m
 # check all integer equations from generator
 tables=defaultdict(list)
 for (l,k),c in v.items():tables[l].append((k,c))
 for idx,r in tensors(d,2):
  q=Counter()
  for (l,k),c in r.items():
   for u,y in tables[l]:q[mulmon(k,u)]+=c*y
  if any(q.values()):raise ValueError((idx,[(a,t) for a,t in q.items() if t][:3]))
 name=''.join(map(str,target));print(name,len(v),max(map(abs,v.values())))
 with open('../pkg/lifts/'+name+'.txt','w') as f:
  for (l,k),c in sorted(v.items()):print(''.join(map(str,l)),''.join(map(str,k))or'-',c,file=f)
def four():
 import four
 with open('/dev/null','w') as o,contextlib.redirect_stdout(o):sol=four.sol()
 with open('../pkg/lifts/0123.txt','w') as f:
  for l,q in sorted(sol.items()):
   for k,c in sorted(q.items()):print(''.join(map(str,l)),''.join([format(j,'x')for j in sorted(10-i for i in k)])or'-',c,file=f)
if __name__=='__main__':
 if len(sys.argv)>1:extract(*map(int,sys.argv[1:]))
 else:
  four()
  for w,m in ((4,12),(5,24),(6,12)):extract(5,w,m)
