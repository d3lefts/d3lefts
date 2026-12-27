#!/usr/bin/env python3
"""Small independent exact check of the convention baselines; no dependencies."""
from itertools import permutations, combinations
from functools import lru_cache

def pattern(x):
    return tuple(1+sum(y < a for y in x) for a in x)

def shuffled(p,k,t):
    n=len(p)
    classes={}
    for T in combinations(range(n),t):
        classes.setdefault(pattern(tuple(p[i] for i in T)),[]).append(sum(1<<i for i in T))
    for es in classes.values():
        @lru_cache(None)
        def cover(m):
            if not m: return True
            bit=m & -m
            return any(e & bit and e & m == e and cover(m ^ e) for e in es)
        if cover((1<<n)-1): return True
    return False

for k, witness in [(2,(1,4,3,2,5)),(3,(1,11,9,4,5,6,7,8,3,2,10))]:
    w=2*k
    g={p:[] for p in permutations(range(1,w))}
    edges=0
    for p in permutations(range(1,w+1)):
        if not shuffled(p,k,2):
            g[pattern(p[:-1])].append(pattern(p[1:])); edges+=1
    active=set()
    @lru_cache(None)
    def depth(v):
        assert v not in active
        active.add(v)
        d=max((1+depth(u) for u in g[v]),default=0)
        active.remove(v)
        return d
    d=max(map(depth,g)); M=w+d
    assert len(witness)==M-1 and sorted(witness)==list(range(1,M))
    checked=0
    for t in range(2,len(witness)//k+1):
        for i in range(len(witness)-k*t+1):
            assert not shuffled(witness[i:i+k*t],k,t)
            checked+=1
    assert M=={2:6,3:12}[k]
    print(f'k={k} vertices={len(g)} edges={edges} longest={d} N=M={M} witness_windows={checked}')
