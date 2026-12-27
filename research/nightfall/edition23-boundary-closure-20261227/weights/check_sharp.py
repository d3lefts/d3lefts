from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter
W=list(product(range(3),repeat=5))
def typ(w):return (w[:2].count(0),w[2:].count(0))
mass={(0,1):F(6),(0,2):F(2),(1,0):F(4),(1,1):F(4),(2,3):F(4,3)}
counts=Counter(map(typ,W))
weight={w:mass.get(typ(w),F(0))/counts[typ(w)] for w in W}
assert sum(weight.values())==F(52,3)
assert all(w==(0,)*5 or w[:2]!=(0,0) or weight[w]==0 for w in W)
m=[]
for i,j in combinations(range(5),2):
 for a,b in product(range(3),repeat=2):
  z=sum(v for w,v in weight.items() if w[i]==a and w[j]==b)
  assert z<=2
  m.append(z)
print('PASS all',len(m),'cell capacities; exact total',sum(weight.values()),'maximum cell mass',max(m))
