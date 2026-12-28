"""A separate orbit optimization on the two boundary layers of the Boolean cube."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from collections import Counter

@lru_cache(None)
def orbit(m,q,k):
    test=set(range(k))
    def average(bought):
        values=[test.isdisjoint(s) for s in combinations(range(m),bought)]
        return Fraction(sum(values),len(values))
    return average(q),average(q-1)

def systems(left,previous=(1,1),prefix=()):
    if prefix:
        yield prefix
    for m in range(previous[0],left+1):
        for q in range(1,m+1):
            if (m,q)>=previous:
                yield from systems(left-m,(m,q),prefix+((m,q),))

def optimize(s,r):
    # Mixed features never contribute missed mass on a maximal failure.
    # Uniformity under internal permutations makes each orbit constant on a layer.
    # Normalize missed mass to at least one for each maximal failure.
    minimum=0
    for m,q in s:
        modes=[orbit(m,q,k) for k in range(1,1+min(m,r))]
        minimum+=min(ok/bad for ok,bad in modes if bad)
    return minimum

if __name__=='__main__':
    tally=Counter()
    first=[]
    hist=Counter()
    for s in systems(10):
        n=sum(m for m,q in s)
        best=None
        for r in range(1,n+1):
            exact=optimize(s,r)
            t=[m-q+1 for m,q in s]
            claimed=sum(1-Fraction(min(r,h),h) for h in t)
            assert exact==claimed
            tally['separable' if exact<1 else 'equality' if exact==1 else 'strictly above']+=1
            if exact<1 and best is None:
                best=r
        assert best
        hist[best]+=1
        if n<=8 and best>2:
            first.append(s)
    assert first==[((4,1),(4,1))]
    print(sum(hist.values()),'unordered systems with at most ten labels',dict(sorted(hist.items())))
    print(sum(tally.values()),'rank cases by optimized passing loss',dict(tally))
    print('All obstructions at rank 2 through eight labels', first)
    print('Quartets, ranks 1-4, normalized passing loss:',*[optimize(first[0],r) for r in range(1,5)])
