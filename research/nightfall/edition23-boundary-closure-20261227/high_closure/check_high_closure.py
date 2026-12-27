from itertools import product, combinations
from fractions import Fraction
from pathlib import Path
import json
p=Path(__file__).parent
W=list(product(range(3),repeat=5))
B=[(i,j,a,b) for i,j in combinations(range(5),2) for a,b in product(range(3),repeat=2)]
m=[sum(1<<r for r,w in enumerate(W) if w[i]==a and w[j]==b) for i,j,a,b in B]
codes=[]
for line in (p/'codes.txt').read_text().splitlines():
 n,*S=line.split();assert len(S)==int(n);codes.append(S)
# Pack certificates for 7 normal forms; exact listed ambient-disjoint cells.
pack={
 '00000 01111 10122':[20,30,31,33,34,83,86],
 '00000 01111 10222':[11,21,22,24,25,65,68],
 '00000 01111 12222':[2,12,13,15,16,38,41],
 '00000 01111 10122 12201':[2,6,8,22,48,50],
 '00000 01111 10122 22201':[2,4,5,15,16,38],
 '00000 01111 10122 12201 21220':[2,4,15,16,38],
 '00000 01111 10122 12201 21220 22012':[2,4,16,38]}
certs=json.loads((p/'dual_certificates.json').read_text())
assert [c['S'] for c in certs]==codes and len(codes)==12
for c in certs:
 S=c['S'];s=len(S); sm=sum(1<<W.index(tuple(map(int,w))) for w in S)
 assert all(sum(a!=b for a,b in zip(u,v))>=4 for u,v in combinations(S,2))
 weights=[(int(j),Fraction(w)) for j,w in c['weights']]
 assert all(0<=j<len(B) and w>0 and not m[j]&sm for j,w in weights)
 assert len({j for j,w in weights})==len(weights)
 for u in range(len(W)):
  if not sm>>u&1:assert sum(w for j,w in weights if m[j]>>u&1)<=1
 lb=s+2*sum(w for j,w in weights)
 assert lb==Fraction(c['lower_bound'])
 key=' '.join(S)
 if key in pack:
  P=pack[key]
  assert len(set(P))==10-s and not any(m[j]&sm for j in P)
  assert all(not m[i]&m[j] for i,j in combinations(P,2))
  print('PASS static packing',key,'cells',P,'dual bound',lb)
 else:
  assert lb>17
  print('PASS impossible at <=17',key,'dual bound',lb)
print('PASS all 12 exact normal forms: 7 static packings and 5 rational exclusions')
# Note: normal form completeness is checked by compile and cmp of enumerate_singleton_codes.cpp.
