#!/usr/bin/env python3
"""Exact finite regression tests. No floating point and no general theorem certification."""
from collections import defaultdict
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from operator import xor
from random import Random
from math import comb


def X(values):
    return reduce(xor, values, 0)


def row(w):
    # Each local code 0,1,2 means e0,e1,e0+e1, respectively.
    if w is None:
        return 0
    return sum(1 << sum(b << j for j, b in enumerate(bits))
               for bits in product(*[(0,) if c == 0 else (1,) if c == 1 else (0, 1) for c in w]))


def near(a,b,r):
    return a is b if a is None or b is None else sum(x != y for x,y in zip(a,b)) <= r


def components(words,r):
    unseen=set(range(len(words))); blocks=[]
    while unseen:
        seed=min(unseen); unseen.remove(seed); block={seed}; queue=[seed]
        while queue:
            i=queue.pop()
            adjacent={j for j in unseen if near(words[i],words[j],r)}
            unseen-=adjacent; block|=adjacent; queue.extend(adjacent)
        blocks.append(tuple(sorted(block)))
    return tuple(blocks)


def check_tuple(words, values):
    d=len(words); r=max(0,d-2); blocks=components(words,r)
    v=[values[w] for w in words]
    # Independent comparator: enumerate all zero-XOR masks, including nonminimal.
    for mask in range(1,1<<d):
        if X(v[i] for i in range(d) if mask>>i&1)==0:
            assert all(X(v[i] for i in block if mask>>i&1)==0 for block in blocks), (words,mask,blocks)
    active=tuple(i for block in blocks if X(v[i] for i in block) for i in block)
    assert X(v)==X(v[i] for i in active)
    assert bool(active)==bool(X(v))
    return active


def localization():
    checked=0
    for L,d in [(1,2),(2,3),(3,3),(3,4)]:
        labels=[None]+list(product(range(3),repeat=L)); values={w:row(w) for w in labels}
        assert len(set(values.values()))==len(labels)
        # Multisets suffice for zero-subset invariance under slot permutation.
        for ids in combinations_with_replacement(range(len(labels)),d):
            check_tuple(tuple(labels[i] for i in ids),values); checked+=1
    rng=Random(20261125)
    for L,d in [(5,5),(6,6),(8,6)]:
        labels=[None]+list(product(range(3),repeat=L)); values={w:row(w) for w in labels}
        for _ in range(1500):
            words=rng.choices(labels,k=d)
            # Force padding and local triangles in two thirds of fixtures.
            if _%3==0:
                words[1]=words[0]
            elif _%3==1:
                base=list(rng.choice(labels[1:])); j=rng.randrange(L)
                for i in range(3):
                    b=base.copy(); b[j]=i; words[i]=tuple(b)
            check_tuple(tuple(words),values); checked+=1
    return checked


def shift_masks():
    checked=0
    for L,r in [(1,0),(2,1),(3,2),(3,3)]:
        labels=[None]+list(product(range(3),repeat=L))
        shifts=[t for t in product(range(3),repeat=L) if sum(bool(x) for x in t)<=r]
        assert len(shifts)==sum(comb(L,j)*2**j for j in range(min(r,L)+1))
        for a,b in product(labels,repeat=2):
            total=0
            for t in shifts:
                if a is None and any(t): continue
                target=None if a is None else tuple((x+y)%3 for x,y in zip(a,t))
                # E[r_target r_b] exact independent-sign correlation.
                total+=int(target==b)
            assert total==int(near(a,b,r))
            checked+=1
    return checked


def pattern(words,values):
    d=len(words); r=d-2
    edges=tuple((i,j) for i,j in combinations(range(d),2) if near(words[i],words[j],r))
    blocks=components(words,r)
    zero=tuple(b for b in blocks if not X(values[words[i]] for i in b))
    active=tuple(i for i in range(d) if all(i not in b for b in zero))
    return (edges,zero),active


def contract_compare(labels,coefficients):
    values={w:row(w) for w in labels}
    direct=defaultdict(int); tables=defaultdict(lambda:defaultdict(int))
    count=0
    for words,c in coefficients:
        count+=1
        direct[X(values[w] for w in words)]+=c
        key,active=pattern(words,values)
        tables[key][tuple(words[i] for i in active)]+=c
    regrouped=defaultdict(int); mixed=False
    for key,table in tables.items():
        for b,c in table.items():
            z=X(values[w] for w in b)
            assert bool(b)==bool(z)
            regrouped[z]+=c
            if b and key[1]: mixed=True
    assert {z:c for z,c in direct.items() if c}=={z:c for z,c in regrouped.items() if c}
    assert mixed, 'no active-plus-contracted pattern tested'
    return count,len(tables),direct


def circuit_check():
    # Exact T=3 complex circuit: normalized 4x4 real Hadamard, then
    # interleaved diagonal i phases, and high-rank terminal projection.
    # Track complex numbers as Gaussian integer pairs; use a common denominator.
    # Initial state e0; two Hadamards H/2 before second and third queries,
    # first Hadamard H/2 before first query. Amplitude denominator 8.
    H=[[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]
    labels=[None,(0,)*5,(1,)*5,(0,0,0,0,2)]
    v={w:row(w) for w in labels}
    def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def scale(a,k): return (a[0]*k,a[1]*k)
    def add(a,b): return (a[0]+b[0],a[1]+b[1])
    phase=[(1,0),(0,1),(-1,0),(0,-1)]
    # Output effect: projection onto first two vectors after a final H/2.
    # Then paths have denominator 16, and acceptance denominator 256.
    paths=[]
    for a,b,c in product(range(4),repeat=3):
        coeff=scale(mul(phase[b],phase[c]),H[a][0]*H[b][a]*H[c][b])
        out=[scale(coeff,H[t][c]) for t in range(2)]
        paths.append(((labels[a],labels[b],labels[c]),out))
    def coefficients():
        for (a,u),(b,w) in product(paths,repeat=2):
            c=sum(x[0]*y[0]+x[1]*y[1] for x,y in zip(u,w))
            yield a+b,c
    count,patterns,fourier=contract_compare(labels,coefficients())
    # Independently evaluate actual circuit at all 2^3 candidate phase signs;
    # compare Fourier reconstruction on the realizable hidden characters.
    nonzero=labels[1:]; freq_to_mask={}
    for m in range(8):
        z=X(v[w] for j,w in enumerate(nonzero) if m>>j&1)
        assert z not in freq_to_mask
        freq_to_mask[z]=m
    for secret in range(8):
        signs=[1]+[(-1)**((secret>>j)&1) for j in range(3)]
        state=[(1,0),(0,0),(0,0),(0,0)]
        def had(st):
            return [reduce(add,(scale(st[j],H[i][j]) for j in range(4)),(0,0)) for i in range(4)]
        for t in range(3):
            state=had(state)
            if t: state=[mul(a,p) for a,p in zip(state,phase)]
            state=[scale(a,b) for a,b in zip(state,signs)]
        state=had(state)
        direct=sum(a*a+b*b for a,b in state[:2])
        predicted=sum(c*(-1)**((freq_to_mask[z]&secret).bit_count()%2) for z,c in fourier.items())
        assert direct==predicted and 0<=direct<=256
    return count,patterns,8


def padded_fibers():
    # At d=4 with dummy: fixed frequency a and raw paths (a,b,b,0).
    # Distant padding is contracted, near padding stays in active tuple.
    results=[]
    for L in range(3,9):
        a=(0,)*L; labels=list(product(range(3),repeat=L)); values={w:row(w) for w in labels}; values[None]=0
        active=set(); raw=0; collapsed=0
        for b in labels:
            words=(a,b,b,None); raw+=1
            assert X(values[w] for w in words)==values[a]
            _,I=pattern(words,values); retained=tuple(words[i] for i in I)
            active.add(retained)
            if not near(a,b,2):
                assert retained==(a,); collapsed+=1
        D=sum(comb(L,j)*2**j for j in range(3))
        assert len(active)==D+1 and collapsed==3**L-D
        results.append((L,raw,len(active),collapsed))
    return results


if __name__=='__main__':
    print('zero-subset/component checks:',localization())
    print('near-mask pair checks:',shift_masks())
    rng=Random(417)
    labels=[None,(0,)*5,(1,)*5,(2,)*5,(0,0,0,0,1),(0,0,0,0,2)]
    print('arbitrary signed 6-linear terms / patterns:',contract_compare(labels,((w,rng.randrange(-7,8)) for w in product(labels,repeat=6)))[:2])
    print('complex T=3 circuit path pairs / patterns / direct inputs:',circuit_check())
    print('padding L / raw / active distinct / contracted:',padded_fibers())
    print('PASS — exact finite regressions; not a universal proof or independent review')
