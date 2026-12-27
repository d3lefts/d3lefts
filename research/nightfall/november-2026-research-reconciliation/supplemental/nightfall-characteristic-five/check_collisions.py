"""Extracted from the supplied v2 checker without changing the fixture function."""
from itertools import product
from collections import Counter
import json


def collision_multiplicity():
    # Separate auxiliary theorem in F5^2. Enumerates all normalized proper 4-cubes and translations.
    grid=list(product(range(5),repeat=2))
    def add(a,b):return tuple((x+y)%5 for x,y in zip(a,b))
    def image(columns):
        pts=[(0,0)]
        for v in columns:pts += [add(a,v) for a in pts]
        return pts
    minimum=99999
    proper=0
    hist=Counter()
    for v,w in product(grid,repeat=2):
        pts=image(((1,0),(0,1),v,w))
        if len(set(pts))!=16:continue
        proper+=1
        setpts=set(pts)
        for c in grid:
            target=tuple((-2*z)%5 for z in c)
            pair_count=sum(1 for p in pts for q in pts if add(p,q)==target)
            fixed_count=sum(1 for p in pts if add(p,p)==target)
            assert fixed_count<=1
            collisions=(pair_count-fixed_count)//2
            assert pair_count-fixed_count==2*collisions
            assert pair_count>=7 # ceil(phi^4)=7; Lovasz-kernel equality consequence
            assert collisions>=3
            minimum=min(minimum,collisions)
            hist[collisions]+=1
    assert proper==88 and sum(hist.values())==2200
    return {'normalized_proper_cubes':proper,'translations':2200,
            'minimum_opposite_pair_collisions':minimum,
            'collision_counts':{str(k):hist[k] for k in sorted(hist)}}


if __name__ == "__main__":
    print(json.dumps(collision_multiplicity(), indent=2, sort_keys=True))
