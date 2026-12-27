"""Exact verification of the 11-word covering, distance, and terminal-tier proof incidence."""
from itertools import product,combinations
from collections import Counter
from math import comb
w=(0,1,1,1,2)
A=[(0,)*5]
for s in range(5):
 t=w[s:]+w[:s];A.extend((t,tuple((-v)%3 for v in t)))
assert len(A)==len(set(A))==11
assert all(len({tuple(a[i] for i in J) for a in A})==3**2 for J in combinations(range(5),2))
dist=Counter(sum(a!=b for a,b in zip(u,v)) for u,v in combinations(A,2))
assert dist=={3:20,4:35}
W=[tuple(v for i in range(5) for v in (x[i],(x[i]+a[i])%3)) for x in product(range(3),repeat=5) for a in A]
assert len(W)==len(set(W))==2673
for tier in range(6):
 boxes=0; hit_min=10**9; hit_max=0
 for shape in product(range(3),repeat=5):
  if shape.count(2)!=tier:continue
  J=[2*i+j for i,t in enumerate(shape) for j in ([0,1] if t==2 else [t])]
  hist=Counter(tuple(w[j] for j in J) for w in W)
  count=3**(5+tier)
  boxes+=count; hit_min=min(hit_min,min(hist.values()) if len(hist)==count else 0)
  hit_max=max(hit_max,max(hist.values()))
  assert all(1<=m<=11 for m in hist.values())
  if tier<=2:assert len(hist)==count
  else: assert max(hist.values())==1
 print('PASS tier',tier,'boxes',boxes,'hit range',hit_min,hit_max)
B=[comb(5,i)*8**(5-i)*14**i for i in range(6)]
H=sum(B[:3]);P=sum(B[i]*3**(5+i) for i in range(3))
assert H==1323008
print('PASS terminal demand',H,'price',P,'certificate pairs',len(W),'distance histogram',dict(sorted(dist.items())))
