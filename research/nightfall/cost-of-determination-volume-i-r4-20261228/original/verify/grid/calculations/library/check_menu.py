"""Verify the actual witness file without importing the generator."""
import json
from itertools import combinations,product
from pathlib import Path
if not __debug__:raise SystemExit('Assertions required')
v=json.loads((Path(__file__).parent/'tables/witness_65.json').read_text())
assert v['q']==65
def cells(mask):
    assert isinstance(mask,int) and 0<=mask<=511
    return frozenset(divmod(i,3) for i in range(9) if mask&(1<<i))
s={i:cells(i) for i in range(512)}
def ok(m):
    o=s[511]-s[m]
    return any(x==u or y==w for (x,y),(u,w) in combinations(o,2))
R=[frozenset(product(i,j)) for i in combinations(range(3),2) for j in combinations(range(3),2)]
allowed=[m for m in s if ok(m)]
H={a:{j for j,r in enumerate(R) if r<=s[a]} for a in allowed}
assert len(H)==478
bundles=v['classes']
assert sorted(map(len,bundles))==[3]*8+[9]*14
assert sorted(a for group in bundles for a in group)==sorted(a for a in H if H[a])
for group in bundles:assert sorted(j for a in group for j in H[a])==list(range(9))
for key,K in [('unrestricted',603),('cartesian',792)]:
    labels={tuple(x) for x in v[key]}
    assert len(labels)==len(v[key])==K
    A={x for x,y in labels};B={y for x,y in labels}
    assert (set(product(A,B))==labels)==(key=='cartesian')
    hits={(i,j):0 for i,j in product(range(9),repeat=2)}
    for a,b in labels:
        for p in product(H[a],H[b]):hits[p]+=1
    assert min(hits.values())>=65
    print('PASS',key,len(labels),'distinct eligible pairs',len(A),len(B),'axis sizes, minimum / maximum hits',min(hits.values()),max(hits.values()))
# Separate capacity lower bounds. Prefix sums are over individual reports.
def min_count(weights,need):
    total=0
    for j,u in enumerate(sorted(weights,reverse=True),1):
        total+=u
        if total>=need:return j
    raise ValueError(need)
weights=[len(w) for w in H.values()]
assert min_count((x*y for x in weights for y in weights),81*65)==603
one=[0]+[min_count(weights,i*9) for i in range(1,23)]
assert min(one[a]*one[b] for a,b in product(range(1,23),repeat=2) if a*b>=65)==792
print('PASS independent lower bounds for demand 65')

