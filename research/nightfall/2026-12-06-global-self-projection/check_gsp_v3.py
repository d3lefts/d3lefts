#!/usr/bin/env python3
"""Author-side exact finite checks. No claim of independent human review.
A: general coarsest stochastic partition refinement. B: directly test all
candidate partitions by equality of marginal transition probability vectors.
Integer kernel weights have a fixed common denominator at each recipient.
"""
from itertools import product
from collections import defaultdict
from random import Random
from check_gsp_v1 import partitions

def step(s,q):
    c,a,b,*x=s; u=sum(x)
    return tuple(z%q for z in (c+a+b,a+u,b-u,*(v+c for v in x)))

def signatures(states, kernels, ps):
    out={}
    for x in states:
        sig=[]
        for i,p in enumerate(ps):
            v=[0]*len(set(p))
            for j,w in enumerate(kernels[i][x]):v[p[j]]+=w
            sig.append(tuple(v))
        out[x]=tuple(sig)
    return out

def canonical(vals):
    d={};return tuple(d.setdefault(x,len(d)) for x in vals)

def refine(ds,states,kernels,records):
    ps=tuple(canonical(r) for r in records)
    while True:
        sig=signatures(states,kernels,ps);new=[]
        for j,d in enumerate(ds):
            contexts=list(product(*(range(di) for i,di in enumerate(ds) if i!=j)))
            new.append(canonical((ps[j][v],tuple(sig[c[:j]+(v,)+c[j:]] for c in contexts)) for v in range(d)))
        new=tuple(new)
        if new==ps:return ps
        ps=new

def feasible(states,kernels,records,ps):
    sig=signatures(states,kernels,ps);seen={}
    for x in states:
        key=tuple(p[v] for p,v in zip(ps,x)); val=(tuple(r[v] for r,v in zip(records,x)),sig[x])
        if key in seen and seen[key]!=val:return False
        seen[key]=val
    return True

def brute(ds,states,kernels,records):
    sizes=[list(map(lambda p:len(set(p)),partitions(d))) for d in ds]
    valid=[ps for ps in product(*(partitions(d) for d in ds)) if feasible(states,kernels,records,ps)]
    return tuple(min(len(set(p[i])) for p in valid) for i in range(len(ds)))

cnt=0; weakcnt=0
for q,k in [(2,1),(2,2),(2,3),(2,5),(3,1),(3,2),(3,3),(5,1),(5,2),(7,1)]:
    ds=[q]*(k+3);states=list(product(range(q),repeat=k+3)); period=q
    while period<4:period*=q
    for s in states:
        t=s
        for _ in range(period):t=step(t,q)
        assert t==s
        assert (step(s,q)[0],(step(s,q)[1]+step(s,q)[2])%q)==((s[0]+s[1]+s[2])%q,(s[1]+s[2])%q)
        cnt+=1
    assert len({(s[0],step(s,q)[0]) for s in states})==q*q
    # Compare exact prediction fibers when all other blocks fixed; hidden x never matters.
    for i in range(k+3):
        r=[0]*(k+3);vals=set()
        for v in range(q):
            r[i]=v;t=tuple(r);vals.add((t[0],step(t,q)[0]))
        assert len(vals)==(q if i<3 else 1)
        weakcnt+=1
print('PASS recurrent scalar states:',cnt,'; weak fiber tests:',weakcnt)
# Full nonlinear partition enumeration in cancellation network, integer noise weights.
noisechecks=0
for q,k in [(2,1),(2,2),(2,3),(3,1)]:
    ds=[q]*(k+3);states=list(product(range(q),repeat=k+3));records=[tuple(range(q))]+[(0,)*q]*(k+2)
    for eta in (0,1,2):
        # weight q+1-eta at noiseless symbol, eta at each other symbol;
        # eta=2 is uniform when q=3; choose direct uniform case separately below
        def weights(v):return tuple((q+1-eta if j==v else eta) for j in range(q))
        kernels=[{s:weights(step(s,q)[i]) for s in states} for i in range(k+3)]
        expected=tuple(len(set(p)) for p in refine(ds,states,kernels,records))
        actual=brute(ds,states,kernels,records)
        assert expected==actual
        assert expected==((q,)+(1,)*(k+2) if q+1-eta==eta else (q,)*(k+3))
        noisechecks+=1
print('PASS exact stochastic cancellation partition comparisons:',noisechecks)
# Random stochastic kernels, including input-independent and partially informative ones.
rng=Random(4052026); randomtests=0
for ds in [(2,2),(2,3),(3,3),(2,2,2)]:
    states=list(product(*(range(d) for d in ds)))
    for _ in range(40):
        records=[tuple(rng.randrange(2) for _ in range(d)) for d in ds]
        kernels=[]
        for i,d in enumerate(ds):
            # one fixed denominator 4; probability vector is counts from four draws.
            kernels.append({s:tuple(draws.count(v) for v in range(d)) for s in states for draws in [[rng.randrange(d) for _ in range(4)]]})
        assert tuple(len(set(p)) for p in refine(ds,states,kernels,records))==brute(ds,states,kernels,records)
        randomtests+=1
print('PASS random exact stochastic arbitrary-partition comparisons:',randomtests)
# Hamming prefix control, uniform guesses, direct integer error count.
hc=0
for n in range(1,5):
    for b in range(n+1):
        total=sum(((a^c)^((a^c)&((1<<b)-1))).bit_count() for a,c in product(range(1<<n),repeat=2))
        assert 2*total==(1<<(2*n))*(n-b)
        hc+=1
print('PASS exact Hamming prefix error cases:',hc)
