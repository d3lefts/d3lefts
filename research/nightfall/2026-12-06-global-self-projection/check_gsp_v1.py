#!/usr/bin/env python3
"""Finite falsification controls for GSP v1. Standard library only.
Engine A: backward row-space propagation. Engine B: enumerate arbitrary local
partitions, check output preservation and transition congruence directly.
These checks are author-side and finite, not independent review.
"""
from itertools import product
from random import Random

def dot(a,b): return (a&b).bit_count()%2

def apply(A,x): return sum(dot(r,x)<<i for i,r in enumerate(A))

def span(rows):
    s={0}
    for r in rows: s |= {v^r for v in s}
    return s

def pull(r,A):
    y=0
    for i,a in enumerate(A):
        if r>>i&1:y^=a
    return y

def spaces(A,C,ds):
    offsets=[sum(ds[:i]) for i in range(len(ds))]
    V=[span(c) for c in C]
    while True:
        W=[set(v) for v in V]
        for i,di in enumerate(ds):
            for j,dj in enumerate(ds):
                block=[(r>>offsets[j])&((1<<dj)-1) for r in A[offsets[i]:offsets[i]+di]]
                W[j]=span(W[j]|{pull(r,block) for r in V[i]})
        if W==V:return V
        V=W

def partitions(n):
    def go(a):
        if len(a)==n:yield tuple(a);return
        for v in range(max(a,default=-1)+2):yield from go(a+[v])
    return tuple(go([]))

def exhaustive(A,C,ds):
    offsets=[sum(ds[:i]) for i in range(len(ds))]
    xs=list(product(*(range(1<<d) for d in ds)))
    ys=[];outs=[]
    for x in xs:
        z=apply(A,sum(v<<o for v,o in zip(x,offsets)))
        ys.append(tuple((z>>o)&((1<<d)-1) for o,d in zip(offsets,ds)))
        outs.append(tuple(tuple(dot(r,v) for r in c) for c,v in zip(C,x)))
    feasible=[]
    for ps in product(*(partitions(1<<d) for d in ds)):
        seen={};ok=True
        for x,y,o in zip(xs,ys,outs):
            k=tuple(p[v] for p,v in zip(ps,x)); val=(o,tuple(p[v] for p,v in zip(ps,y)))
            if k in seen and seen[k]!=val:ok=False;break
            seen[k]=val
        if ok:feasible.append(tuple(len(set(p)) for p in ps))
    return tuple(min(v[i] for v in feasible) for i in range(len(ds)))

def central(A,C,ds):
    W=span(r<<sum(ds[:i]) for i,c in enumerate(C) for r in c)
    while True:
        T=span(W|{pull(r,A) for r in W})
        if W==T:return len(W).bit_length()-1
        W=T

def run():
    tested=0
    # Exhaust all 2-node one-bit linear networks and local output choices.
    for A in product(range(4),repeat=2):
        for c in product(range(2),repeat=2):
            C=[(v,) for v in c]; ds=[1,1]
            assert tuple(map(len,spaces(A,C,ds)))==exhaustive(A,C,ds)
            tested+=1
    # Nonlinear partition search on 2+2 bit state spaces: 15^2 encoders per case.
    rng=Random(20261205)
    for _ in range(100):
        ds=[2,2]; A=[rng.randrange(16) for _ in range(4)]; C=[(rng.randrange(4),) for _ in ds]
        assert tuple(map(len,spaces(A,C,ds)))==exhaustive(A,C,ds)
        tested+=1
    # Diamond feedback: x'=c, a'=x, b'=x, c'=a+b.
    ds=[1]*4; A=[8,1,1,6]; C=[(),(),(),(1,)]
    assert central(A,C,ds)==2
    assert tuple(map(len,spaces(A,C,ds)))==exhaustive(A,C,ds)==(2,2,2,2)
    tested+=1
    # Verify even fanout family for sizes 2,4,6,8, using one-bit blocks.
    for k in (2,4,6,8):
        ds=[1]*(k+2); A=[1<<(k+1)]+[1]*k+[sum(1<<i for i in range(1,k+1))];C=[()]*(k+1)+[(1,)]
        assert central(A,C,ds)==2 and all(len(v)==2 for v in spaces(A,C,ds))
    # Explicit parity feedback ring, exact direct transition checks n=2,3,4; r=2.
    count=0
    for n in (2,3,4):
        for x0,x1,m0,m1 in product(range(1<<n),range(1<<n),range(2),range(2)):
            p0=x0.bit_count()%2;p1=x1.bit_count()%2
            y=(x0^m0,x1^m1,p0^m1,p1^m0)
            actual=(y[0].bit_count()%2,y[1].bit_count()%2,y[2],y[3])
            assert actual==(p0^m0,p1^m1,p0^m1,p1^m0);count+=1
    print(f'PASS: {tested} direct arbitrary-partition network comparisons; 4 fanout ranks; {count} feedback-ring states.')
if __name__=='__main__':run()
