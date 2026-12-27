"""Check regenerated exceptional witnesses without the C++ exact-cover solver."""
from itertools import combinations, permutations
from math import factorial
from pathlib import Path
from functools import lru_cache
import re

def unrank(n,r):
    p=[]; a=list(range(1,n+1))
    for i in range(n-1,-1,-1):
        q,r=divmod(r,factorial(i)); p.append(a.pop(q))
    assert r==0
    return tuple(p)

def pattern(p): return tuple(sorted(range(len(p)),key=p.__getitem__))

def pairings(positions):
    if not positions:
        yield ()
        return
    a,*rest=positions
    for b in rest:
        for tail in pairings([x for x in rest if x!=b]):
            yield ((a,b),)+tail

PAIRINGS=list(pairings(list(range(10))))
assert len(PAIRINGS)==945

def triples(reach):
    for start in range(17):
        groups={}
        for T in combinations(range(start,start+15),3):
            if not all(b in reach[a] or a in reach[b] for a,b in combinations(T,2)): continue
            sig=tuple(b in reach[a] for a,b in combinations(T,2))
            groups.setdefault(sig,[]).append(frozenset(T))
        for masks in groups.values():
            @lru_cache(None)
            def cover(left):
                return not left or any(cover(left-T) for T in masks if min(left) in T and T<=left)
            if cover(frozenset(range(start,start+15))): return True
    return False

def run():
    records=[]; closed_at_triples=0
    for line in Path(__file__).with_name('five_exceptions.txt').read_text().splitlines():
        m=re.fullmatch(r'exception k=5 walk=(\d+) start=(\d+) pattern_rank=(\d+) labels=([\d,]+) tuples=(.*)',line); assert m
        idx,start,rank=map(int,m.group(1,2,3)); labels=tuple(unrank(10,int(i)) for i in m[4].strip(',').split(',')); assert len(labels)==22
        for p in labels:
            assert not any(all(p[a]<p[b] for a,b in matching) or all(p[a]>p[b] for a,b in matching) for matching in PAIRINGS)
        for a,b in zip(labels,labels[1:]): assert pattern(a[1:])==pattern(b[:-1])
        reach=[set() for _ in range(31)]
        for i,p in enumerate(labels):
            for a,b in combinations(range(10),2):
                if p[a]<p[b]: reach[i+a].add(i+b)
                else: reach[i+b].add(i+a)
        assert not triples(reach)
        for mid in range(31):
            for a in range(31):
                if mid in reach[a]: reach[a].update(reach[mid])
        assert all(i not in reach[i] for i in range(31))
        closed_at_triples+=triples(reach)
        T=[tuple(int(i)-1 for i in t.strip(',').split(',')) for t in re.findall(r'\[([\d,]+)\]',m[5])]; assert len(T)==5 and all(len(t)==4 and tuple(sorted(t))==t for t in T)
        assert sorted(i for t in T for i in t)==list(range(start-1,start+19))
        p=unrank(4,rank); assert all((b in reach[a] if p[i]<p[j] else a in reach[b]) for t in T for (i,a),(j,b) in combinations(enumerate(t),2))
        print(f'walk {idx}: offset {start}, pattern {"".join(map(str,p))}, PASS')
        records.append(labels)
    assert len(set(records))==8
    print(f'After closure, triples close {closed_at_triples}/8 exceptions.')
    # Reversal and value complement act on the entire window sequence.
    remaining=set(records); sizes=[]
    while remaining:
        W=next(iter(remaining)); R=tuple(p[::-1] for p in W[::-1]); C=tuple(tuple(11-i for i in p) for p in W); RC=tuple(p[::-1] for p in C[::-1]); orbit={W,R,C,RC}; assert orbit<=set(records); sizes.append(len(orbit)); remaining-=orbit
    print('Exception orbits under reversal and complement:',sorted(sizes))
if __name__=='__main__': run()
