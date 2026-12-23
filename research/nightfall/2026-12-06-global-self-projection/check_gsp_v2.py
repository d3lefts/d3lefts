#!/usr/bin/env python3
"""Author-side finite falsification: direct fibers and histories, no numerical tolerance."""
from itertools import product
from random import Random
from collections import defaultdict
from check_gsp_v1 import spaces, central, apply, span, pull, partitions

def star(s):
    c,*a=s
    u=0
    for v in a:u^=v
    return (c^u,*(v^c for v in a))
count=0
for n,k in [(1,2),(1,4),(1,6),(1,8),(2,2),(2,4),(3,2)]:
    values=range(2**n); states=list(product(values,repeat=k+1)); images={star(s) for s in states}
    assert len(images)==len(states)
    hist=defaultdict(list)
    for s in states:
        t=star(s); assert star(star(star(t)))==s
        hist[s[0],t[0]].append(s);count+=1
    assert len(hist)==2**(2*n) and all(len(v)==2**((k-1)*n) for v in hist.values())
    for i in range(k+1):
        for s in states:
            for x in values:
                if x!=s[i]:
                    t=s[:i]+(x,)+s[i+1:]
                    assert (s[0],star(s)[0])!=(t[0],star(t)[0])
# Direct coset/rectangle checks of the entropy identity on random linear systems.
rng=Random(991); tests=0
for ds in ([1,1],[2,1],[2,2],[1,1,1],[2,2,1]):
    N=sum(ds); offsets=[sum(ds[:i]) for i in range(len(ds))]
    for _ in range(60):
        A=[rng.randrange(1<<N) for i in range(N)];C=[(rng.randrange(1<<d),) for d in ds]
        records=lambda x: tuple(tuple((x>>o & r).bit_count()%2 for o,c in zip(offsets,C) for r in c) for _ in [0])
        def history(x):
            out=[]
            for t in range(N+1):out.append(records(x));x=apply(A,x)
            return tuple(out)
        fibers=defaultdict(list)
        for x in range(1<<N):fibers[history(x)].append(x)
        W=span(r<<o for o,c in zip(offsets,C) for r in c)
        while True:
            T=span(W|{pull(r,A) for r in W})
            if T==W:break
            W=T
        p=[len({r>>o & ((1<<d)-1) for r in W}).bit_length()-1 for o,d in zip(offsets,ds)]
        w=central(A,C,ds); v=[len(r).bit_length()-1 for r in spaces(A,C,ds)]
        assert len(fibers)==1<<w and all(a<=b for a,b in zip(p,v))
        for f in fibers.values():
            fset=set(f); unseen=set(f);sizes=[]
            while unseen:
                root=unseen.pop();queue=[root];size=1
                while queue:
                    x=queue.pop()
                    for o,d in zip(offsets,ds):
                        for z in range(1<<d):
                            y=x^(z<<o)
                            if y in unseen:unseen.remove(y);queue.append(y);size+=1
                sizes.append(size)
            assert len(sizes)==1<<(sum(p)-w) and len(set(sizes))==1
        tests+=1
# Exact Bayes optimal decoder for arbitrary nonlinear partitions of two 2-bit branches.
checks=0
for p1,p2 in product(partitions(4),repeat=2):
    buckets=defaultdict(lambda:defaultdict(int))
    for a,b in product(range(4),repeat=2):buckets[p1[a],p2[b]][a^b]+=1
    good=sum(max(v.values()) for v in buckets.values()); bound=4*min(len(set(p1)),len(set(p2)))
    assert good<=bound;checks+=1
for b in range(3):
    p=tuple(x&((1<<b)-1) for x in range(4)); buckets=defaultdict(lambda:defaultdict(int))
    for a,c in product(range(4),repeat=2):buckets[p[a],p[c]][a^c]+=1
    assert sum(max(v.values()) for v in buckets.values())==4*(1<<b)
print(f'PASS: {count} recurrent states; {tests} fiber/closure comparisons; {checks} nonlinear approximate partition pairs; 3 sharpness cases.')
