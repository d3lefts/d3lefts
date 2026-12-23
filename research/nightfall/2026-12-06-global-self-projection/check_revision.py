"""Exact finite falsification tests, not a proof or independent review."""
from itertools import product
from collections import defaultdict
from fractions import Fraction as F
import random

def par(x): return x.bit_count()%2
def span(rows):
    b={0}
    for x in rows: b |= {y^x for y in b}
    return b

def pull(row,mat):
    z=0
    for j,r in enumerate(mat):
        if row>>j&1: z^=r
    return z

def apply(mat,x): return sum(par(r&x)<<j for j,r in enumerate(mat))
def canon(seq):
    d={};return tuple(d.setdefault(x,len(d)) for x in seq)
def partitions(n):
    if n==0: yield ();return
    for p in partitions(n-1):
        for i in range(max(p,default=-1)+2):yield p+(i,)

rng=random.Random(621)
N=3; states=list(range(8)); masks=(3,4); blocks=(range(4),range(2)); actions=list(product(range(2),repeat=2));
local=lambda x:(x&3,x>>2)
count=0
for trial in range(160):
    # two local actions per node, two bits on first node and one on second
    rows=[[tuple(rng.randrange(8) for _ in range(d)) for a in range(2)] for d in (2,1)]
    offsets=[[rng.randrange(1<<d) for _ in range(2)] for d in (2,1)]
    mats=[rows[0][a]+rows[1][b] for a,b in actions]
    off=[offsets[0][a]|(offsets[1][b]<<2) for a,b in actions]
    trans=[[apply(M,x)^o for x in states] for M,o in zip(mats,off)]
    C=(rng.randrange(4),rng.randrange(2)<<2)
    obs=[tuple(par(c&x) for c in C) for x in states]
    # Independent algorithm: refine observational classes by deterministic transitions.
    labels=canon(obs)
    while True:
        nxt=canon([(labels[x],tuple(labels[t[x]] for t in trans)) for x in states])
        if nxt==labels:break
        labels=nxt
    W=span(C)
    while True:
        w=span(list(W)+[pull(r,M) for M in mats for r in W])
        if w==W:break
        W=w
    assert len(set(labels))==len(W)
    P=[{r&m for r in W} for m in masks]
    V=[span([c]) for c in C]
    while True:
        nv=[span(list(V[j])+[pull(r,M)&masks[j] for M in mats for i in range(2) for r in V[i]]) for j in range(2)]
        if nv==V:break
        V=nv
    # All arbitrary product partitions, not only linear encoders.
    weak=[]; strong=[]
    for p0,p1 in product(partitions(4),partitions(2)):
        z=[(p0[x&3],p1[x>>2]) for x in states]; size=(len(set(p0)),len(set(p1)))
        groups=defaultdict(list)
        for x in states: groups[z[x]].append(x)
        if not all(len({labels[x] for x in g})==1 for g in groups.values()):continue
        weak.append(size)
        if all(len({z[t[x]] for x in g})==1 for t in trans for g in groups.values()):strong.append(size)
    assert tuple(min(s[j] for s in weak) for j in range(2))==tuple(map(len,P))
    assert tuple(min(s[j] for s in strong) for j in range(2))==tuple(map(len,V))
    # Explicit representative construction has the same predictive class after each action.
    for p0,p1 in product(partitions(4),partitions(2)):
        if (len(set(p0)),len(set(p1)))!=tuple(map(len,P)):continue
        z=[(p0[x&3],p1[x>>2]) for x in states]; reps={}
        for x in states:reps.setdefault(z[x],x)
        if any(labels[reps[z[x]]]!=labels[x] for x in states):continue
        for t in trans:
            for x in states:assert labels[t[reps[z[x]]]]==labels[t[x]]
    count+=1
print(f'Controlled linear networks: {count} exact comparisons with all nonlinear local partitions')

# Approximate noisy closure: every noninjective, record-retaining partition
# has at least one same-label pair with output-label TV >= 1-2 eta.
checks=0
for k in (1,2):
    N=k+3; states=list(range(1<<N));
    def step(x):
        c=x&1;a=(x>>1)&1;b=(x>>2)&1;u=par(x>>3)
        return (c^a^b)|((a^u)<<1)|((b^u)<<2)|((x>>3 ^ (((1<<k)-1)*c))<<3)
    for eta in (F(0),F(1,4),F(2,5)):
        weights=[eta**z.bit_count()*(1-eta)**(N-z.bit_count()) for z in states]
        for keep in range(1,1<<N,2):
            if keep==(1<<N)-1:continue
            groups=defaultdict(list); distributions=[]
            for x in states:
                groups[x&keep].append(x);d=defaultdict(F)
                for z,w in enumerate(weights):d[(step(x)^z)&keep]+=w
                distributions.append(d)
            found=False
            for g in groups.values():
                for x,y in product(g,g):
                    d,e=distributions[x],distributions[y]
                    if sum(abs(d[a]-e[a]) for a in set(d)|set(e))/2>=1-2*eta:
                        found=True;break
                if found:break
            assert found
            checks+=1
print(f'Approximate noisy cancellation: {checks} noninjective partition/noise cases')

# All two-node ring states with 3 bits per microscopic register plus record,
# all four action pairs.
checks=0
for x1,m1,x2,m2,a1,a2 in product(range(8),range(2),range(8),range(2),range(2),range(2)):
    p1,p2=par(x1),par(x2)
    micros=(par(x1^(m1^a1)),p1^m2,par(x2^(m2^a2)),p2^m1)
    reduced=(p1^m1^a1,p1^m2,p2^m2^a2,p2^m1)
    assert micros==reduced
    checks+=1
print(f'Controlled feedback ring: {checks} exact transition checks')
checks=0
for n in range(2,7):
    states=list(product(range(1<<n),range(2)))
    for a in range(n):
        # each fixed-action predictive class is determined by m and x_a
        histories=set()
        for x,m in states:
            h=[]
            for _ in range(7):
                h.append(m);x,m=x^(m<<a),(x>>a)&1
            histories.add(tuple(h));checks+=1
        assert len(histories)==4
    assert len({(m,)+tuple((x>>a)&1 for a in range(n)) for x,m in states})==len(states)
print(f'Action-dependent observation: {checks} fixed-action history checks')
