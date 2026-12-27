"""A separate test of the representations in Sections 1.2, 2.8 and 2.9 and 23.1."""
from math import prod,gcd
from itertools import combinations
import numpy as np
def subs(s,n):
    for u in combinations(s,n): yield frozenset(u)
I=frozenset(range(1,10)); A=frozenset([1,2,3,4,5]); B=frozenset([1,2,6,7,8])
R=[A,B]+[I-t for t in subs(I,3) if A&t and B&t]
assert len(R)==78
# The diagonal elements of each difference are proportional to Walsh signs.
raw=np.arange(512)
words=np.array([(raw >> i)&1 for i in range(9)],dtype=np.int64)
sign=np.array([(-1)**words[[i-1 for i in I-e]].sum(0) for e in R])
assert np.all(sign@sign.T==512*np.eye(78))
O=sign.sum(axis=0)
assert np.all((1+sign)@O==512) and np.all((1-sign)@O==-512)
pauli={}
for i in I:
 m=sign.reshape(78,-1,2,1<<(i-1)).sum(axis=2)
 pauli[i]={e for e,t in zip(R,m) if np.any(t)}
# Integral lift of the same recovery task.
pr=[n for n in range(2,399) if all(n%j for j in range(2,n))][:78]
assert len(pr)==78 and len(set(pr))==78
u={i:prod(p for p,e in zip(pr,R) if i not in e) for i in I}
sets=[s for j in range(10) for s in subs(I,j)]
miss={}
for s in sets:
 v=gcd(*(u[i] for i in s))
 ints={e for p,e in zip(pr,R) if v%p==0}
 signs=set(R)-set().union(*(pauli[i] for i in s))
 rows={e for e in R if s.isdisjoint(e)}
 assert ints==signs==rows
 if s: assert v==prod(p for p,e in zip(pr,R) if e in rows)
 miss[s]=rows
for q in (1,5):
 good=set(); cnt=0
 for s in sets:
  faults=set()
  for j in range(q):
   for d in subs(s,j):
    faults.update(miss[s-d])
    cnt+=1
  assert faults=={e for e in R if len(s&e)<q}
  if not faults: good.add(s)
 assert (cnt,len(good),min(map(len,good)))=={1:(512,380,4),5:(16832,2,8)}[q]
 print('demand',q,'purchase-loss pairs',cnt,'accepted',len(good),'min price',min(map(len,good)))
S=frozenset([3,4,5,9])
assert miss[S]=={B} and gcd(*(u[i] for i in S))==pr[1]
print('p. 69 surviving labels',sorted(S),'only missed row',sorted(next(iter(miss[S]))))

