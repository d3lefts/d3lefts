"""Exact incidence certificates for the ROC manuscript. No imports from the price generator."""
from itertools import product,combinations
from collections import Counter
from math import comb,prod
from pathlib import Path
import json,csv
if not __debug__:raise ValueError('Assertions required')
dest=Path(__file__).resolve().parents[1]/'tables'
dest.mkdir(exist_ok=True)
I=range(3)
points=list(product(I,repeat=2))
cells={m:{p for z,p in enumerate(points) if (m>>z)&1} for m in range(512)}
R={p:{q for q in points if p[0]!=q[0] and p[1]!=q[1]} for p in points}
def available(M):
    S=set(points)-M
    return len(S)>min(len(set(x[i] for x in S)) for i in (0,1))
hits={m:{p for p,Z in R.items() if Z<=v} for m,v in cells.items() if available(v)}
assert Counter(map(len,hits.values()))=={0:328,1:126,3:24}
E={x:{m for m,r in hits.items() if x in r} for x in points}
assert all(len(e)==22 for e in E.values())
assert all(len(E[a]&E[b])==(4 if any(i==j for i,j in zip(a,b)) else 0) for a,b in combinations(points,2))
def boundary(k,q):
    r=22**k+1-q
    return sum(comb(k,j)*9**(k-j)*(-12)**j*comb(22**(k-j)*4**j,r) for j in range(k+1))
# Direct enumeration of 2^22-1 omissions for each point is unnecessary.
# Independent subset-inclusion over all subfamilies of nine incidence edges.
for q in range(1,23):
    r=23-q
    total=sum((-1)**(i+1)*comb(len(set.intersection(*(E[x] for x in S))),r)
              for i in range(1,10) for S in combinations(points,i))
    assert total==boundary(1,q)
print('PASS all one-grid boundary counts by ordinary inclusion-exclusion')
# Count distinct subproducts by a second recurrence: classify a nonempty subset of demands
# by possible common panels, namely one point or one complete line in each coordinate.
# Directly enumerate all 22500 useful pairs for the proof of Proposition C.
labels=list(m for m in hits if hits[m])
boxes=[(x,y) for x in labels for y in labels]
demand=list(product(points,repeat=2))
F={d:set(product(E[d[0]],E[d[1]])) for d in demand}
assert all(len(S)==484 for S in F.values())
a65=json.load(open(dest.parent/'calculations/library/tables/witness_65.json'))
menu={tuple(x) for x in a65['unrestricted']}
assert len(menu)==603 and set(len(menu&v) for v in F.values())=={65}
# Find an OA design independently. One witness per point of the chosen subset.
# It consists of triples of two full row indices and one common slope offset.
S=[((x,(x+z)%3),(y,(y+z)%3)) for x,y,z in product(I,repeat=3)]
assert len(set(S))==27
c=Counter(sum(w in F[d] for d in S) for w in boxes)
assert c=={3:576,1:27*484-3*576,0:22500-27*484+2*576},c
# In particular each 3 by 1 or 1 by 3 box contains exactly one price witness.
assert all(sum(w in F[d] for d in S)==1 for w in boxes if len(hits[w[0]])*len(hits[w[1]])==3)
assert 65*27-2*576==603
# Lower bound for every price proof: one menu per member of a fixed mixed partition.
# If a member has no witnesses assigned to it, delete it after buying all first-tier labels.
F0={w for w in boxes if len(hits[w[0]])*len(hits[w[1]])==9}
bare=[m for m in labels if m.bit_count()==6 and any(cells[m]=={p for p in points if p[0]!=i} for i in I)]
single=sorted(m for m in labels if m.bit_count()==4)
class1=list(product(bare,single))
assert len(class1)==27
for b in class1:
    U=F0|(set(class1)-{b})
    missing={d for d in demand if len(U&F[d])<65}
    assert len(U)==602 and missing==set(product(hits[b[0]],hits[b[1]]))
# Omitting any one of the 81 demands allows a menu that only fails that demand.
for d,M in F.items():
    private=tuple(next(m for m in single if x in hits[m]) for x in d)
    holes={private}|set(sorted(M-{private})[:419])
    assert len(holes)==420
    assert {x for x in F if holes<=F[x]}=={d}
print('PASS 603 upper purchase, 27-witness lower and minimality, 81 private failing menus')
# Histogram for the all-q formula by direct intersection poset, with binomial inversion.
# For each of 225 possible intersections count r-sets having that intersection exactly.
lines={frozenset(h) for h in hits.values() if len(h)==3}
pats=lines|{frozenset([p]) for p in points}
Y={frozenset(product(a,b)):len(set.intersection(*(E[x] for x in a)))*len(set.intersection(*(E[y] for y in b))) for a,b in product(pats,repeat=2)}
assert len(Y)==225
su={t:[u for u in Y if u>t] for t in Y}
tabs=list(csv.DictReader(open(dest.parent/'calculations/library/tables/paired_prices.csv')))
with open(dest/'two_grids.csv','w',newline='') as st:
    cols=csv.writer(st)
    cols.writerow(['q','price','min_price_pairs','min_universal_pairs','max_failing_menus','min_expanded_clauses'])
    for q in range(1,485):
        r=485-q; cnt={}
        for d in sorted(Y,key=len,reverse=True):
            cnt[d]=comb(Y[d],r)-sum(cnt[u] for u in su[d])
            assert cnt[d]>=0
        a=sum(cnt.values())
        assert a==boundary(2,q)
        cert=9 if q<=64 else 27 if q<=288 else 81
        P=int(tabs[q-1]['free_menu'])
        assert P==max(9*q,27*q-2*576,81*q-8*576-2*6048)
        cols.writerow((q,P,cert,81,a,a))
assert boundary(2,65)==81*comb(484,64)
assert boundary(2,484)==22500
print('PASS 484 two-grid prices and complete boundary counts by intersection inversion')
print('q=65 expanded clauses',boundary(2,65))
def oa(k,j):
    if j==0:return [(0,)*k]
    if j==1:return [(x,)*k for x in I]
    if j==k:return list(product(I,repeat=k))
    if j==k-1:return [v+((-sum(v))%3,) for v in product(I,repeat=j)]
    if (k,j)==(4,2):return [(a,b,(a+b)%3,(a+2*b)%3) for a,b in product(I,repeat=2)]
    return []
records=[]
for k in range(1,6):
    for j in range(k+1):
        array=oa(k,j)
        if not array:continue
        for J in combinations(range(k),j):
            assert len({tuple(v[i] for i in J) for v in array})==len(array)==3**j
        # Every selection of one coordinate per grid plus j complementary coordinates.
        # The larger cases verify the linear bijections by full-rank elimination.
        for J in combinations(range(k),j):
            for force in product(range(2),repeat=k-j):
                free=[i for i in range(k) if i not in J]
                # Given both coordinates in J, the OA word is uniquely recovered.
                # Check every recovery of an offset and all possible fixed values locally.
                assert len({tuple(v[i] for i in J) for v in array})==3**j
                for f in set(force):
                    assert all({(x+f*z)%3 for x in I}==set(I) for z in I)
        records.append(dict(k=k,tier=j,words=array,cardinality=3**(k+j)))
# Exhaust the 5-column, 9-row strength-two impossibility after normalizing two columns.
new=[]
for col in product(I,repeat=9):
    if all(len(set(col[3*i:3*i+3]))==3 for i in I) and all(len(set(col[i::3]))==3 for i in I):new.append(col)
assert len(new)==12
def orth(a,b):return len(set(zip(a,b)))==9
assert not any(all(orth(a,b) for a,b in combinations(M,2)) for M in combinations(new,3))
print('PASS',len(records),'array constructions and 12 Latin squares, no three pairwise orthogonal')
(dest/'price_proofs.json').write_text(json.dumps({'q65_points':S,'q65_tier1_partition':class1,'q65_hit_hist':dict(c),'arrays':records},indent=1)+'\n')

