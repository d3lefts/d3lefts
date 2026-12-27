"""Alternative control. Enumerate families by deletion of incomparable rows.
Test price on each layer directly. Optimize failed-row subcovers by branching."""
from itertools import combinations
from math import comb
from fractions import Fraction
from functools import lru_cache
if not __debug__:raise RuntimeError('Enable assertions')
def run(n,q):
    X=frozenset(range(n))
    layers=[[frozenset(x) for x in combinations(X,j)] for j in range(n+1)]
    R=[x for items in layers[:q:-1] for x in items]
    def families(L,sofar=()):
        if not L:
            if sofar:yield sofar
            return
        x=L[-1]
        yield from families(L[:-1],sofar)
        yield from families([r for r in L[:-1] if not x<=r],sofar+(x,))
    def work(A,d):
        for i,us in enumerate(layers):
            if any(all(len(u&x)>=d for x in A) for u in us):break
        bad=tuple(tuple(k for k,x in enumerate(A) if len(u&x)<d) for u in layers[i-1])
        cover=[sum(1<<j for j,v in enumerate(bad) if k in v) for k in range(len(A))]
        @lru_cache(None)
        def best(mask):
            if not mask:return 0
            j=min((r for r in range(len(bad)) if mask>>r&1),key=lambda r:len(bad[r]))
            return 1+min(best(mask&~cover[k]) for k in bad[j])
        return i,best((1<<len(bad))-1)
    opt=one=Fraction(0);tot=ties=0
    for A in families(R):
        c,b=work(A,q)
        g,f=work(A,q+1)
        x=Fraction(b,f)
        if x>opt:opt=x;ties=0
        ties+=x==opt;tot+=1
        if g==c+1:one=max(one,x)
    print("N,q",n,q,"families",tot,"ratio",str(opt),"one-step",str(one),"ties",ties)
for n in range(2,6):
    for q in range(1,n):run(n,q)

