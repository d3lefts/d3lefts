"""Write the two competing purchases for demand 65 as pairs of nine-bit masks.
Import purchase(k,q) for any k>=1, 1<=q<=22**k. Output is a stream of label tuples.
"""
from itertools import product,permutations,combinations,islice,chain
from pathlib import Path
import json
U=511
rows=[7,56,448]
cols=[73,146,292]
targets=[U^(r|c) for r in rows for c in cols]
forbidden=[U^sum(1<<(3*i+p[i]) for i in range(3)) for p in permutations(range(3))]
legal=[m for m in range(512) if all((m&b)!=b for b in forbidden)]
def classes():
    for group in (rows,cols):
        yield [U^m for m in group]
        for j in range(3):
            yield [(U^m)|[1<<i for i in range(9) if m>>i&1][j] for m in group]
    one=[m for m in legal if sum((m&r)==r for r in targets)==1]
    yield from zip(*[[m for m in one if (m&r)==r] for r in targets],strict=True)
bundle=list(classes())
def by_size(k):
    for j in range(k+1):
        for S in combinations(range(k),j):
            yield from product(*(range(8,22) if i in S else range(8) for i in range(k)))
def purchase(k,q):
    if k<1 or q<1 or q>22**k:raise ValueError('Demand outside the feasible range')
    for ids in by_size(k):
        yield from product(*(bundle[i] for i in ids))
        q-=1
        if not q:return
if __name__=='__main__':
    base=Path(__file__).parent/'tables'
    base.mkdir(exist_ok=True)
    a=list(purchase(2,65));b=list(product(chain(*bundle[:8]),chain(*bundle[:9])))
    assert len(a)==603 and len(b)==792
    data=dict(q=65,format='masks. Bit zero means site 1. Sites run across rows. Set bits specify the region included.',classes=bundle,unrestricted=a,cartesian=b)
    (base/'witness_65.json').write_text(json.dumps(data,sort_keys=True)+'\n')

