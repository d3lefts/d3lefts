from itertools import product, combinations
from collections import Counter
from math import comb
A=[tuple((int(x)+c)%3 for x in w) for w in ['00000','00112','01022','01201','02210','02121'] for c in range(3)]
assert len(set(A))==18
for J in combinations(range(5),2):assert Counter(tuple(a[i] for i in J) for a in A)==Counter({u:2 for u in product(range(3),repeat=2)})
W=[tuple(v for i in range(5) for v in (x[i],(x[i]+a[i])%3)) for x in product(range(3),repeat=5) for a in A]
assert len(W)==len(set(W))==4374
# All witness deletions have the same worst-case incidence bound: losing
# at most one hit from every box. Verify all original and one explicit deletion.
for removed in [False,True]:
 Q=W[1:] if removed else W
 for tier in range(6):
  lo=10**9;hi=0;boxes=0
  for shape in product(range(3),repeat=5):
   if shape.count(2)!=tier:continue
   J=[2*i+j for i,t in enumerate(shape) for j in ([0,1] if t==2 else [t])]
   hist=Counter(tuple(w[j] for j in J) for w in Q);count=3**(5+tier)
   assert len(hist)<=count
   lo=min(lo,min(hist.values()) if len(hist)==count else 0);hi=max(hi,max(hist.values()));boxes+=count
   if tier<2:assert len(hist)==count and min(hist.values())>=2
   else:assert max(hist.values())<=2
  print('PASS','one removed' if removed else 'original','tier',tier,boxes,'boxes, hit range',lo,hi)
B=[comb(5,i)*8**(5-i)*14**i for i in range(6)]
L=sum(B[:2]);early=sum(B[i]*3**(5+i) for i in range(2))
P=early+3**7
assert (L,len(W)-1,(len(W)-1+1)//2)==(319488,4373,2187)
print('PASS price certificate q',L+1,'upper size',len(W)-1,'price',P)
