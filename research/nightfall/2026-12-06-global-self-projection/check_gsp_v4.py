#!/usr/bin/env python3
"""Exact author-side regression and falsification controls for the v4 additions.
Compare contextual classes with exhaustive arbitrary partitions; verify the
replacement by exact rational trace equivalence of the original/reduced union.
No numerical tolerances, no claim of independent human or kernel verification.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from check_gsp_v1 import partitions

def canon(seq):
    d={};return tuple(d.setdefault(v,len(d)) for v in seq)

def trace_basis(K,O):
    # Unnormalized trace probability vectors, D_y K v; exact rational basis.
    n=len(O); piv={}; queue=[]
    def add(v):
        w=list(map(F,v))
        for j,b in sorted(piv.items()):
            a=w[j]
            if a:w=[x-a*y for x,y in zip(w,b)]
        for j,a in enumerate(w):
            if a:
                w=tuple(x/a for x in w);piv[j]=w;queue.append(w);return
    add([1]*n)
    for v in queue:
        z=[sum(a*b for a,b in zip(row,v)) for row in K]
        for y in set(O):add([z[i] if O[i]==y else 0 for i in range(n)])
    return tuple(tuple(v[i] for v in queue) for i in range(n))

def local_classes(ds,states,T):
    idx={x:i for i,x in enumerate(states)}
    return tuple(canon(tuple(T[idx[c[:j]+(v,)+c[j:]]] for c in product(*(range(d) for i,d in enumerate(ds) if i!=j))) for v in range(ds[j])) for j in range(len(ds)))

def verify(ds,local,records):
    states=list(product(*(range(d) for d in ds)));ix={s:i for i,s in enumerate(states)}
    def trans(s,t):
        p=F(1)
        for j,v in enumerate(t):p*=local[j][s][v]
        return p
    K=[[trans(s,t) for t in states] for s in states]
    O=[tuple(r[v] for r,v in zip(records,s)) for s in states]
    T=trace_basis(K,O);ps=local_classes(ds,states,T)
    def feasible(qs):
        seen={}
        for s,t in zip(states,T):
            z=tuple(q[v] for q,v in zip(qs,s))
            if z in seen and seen[z]!=t:return False
            seen[z]=t
        return True
    if max(ds)<=3:
        candidates=[q for q in product(*(partitions(d) for d in ds)) if feasible(q)]
        assert tuple(len(set(p)) for p in ps)==tuple(min(len(set(q[i])) for q in candidates) for i in range(len(ds)))
    zs=list(product(*(range(len(set(p))) for p in ps)));iz={z:i for i,z in enumerate(zs)}
    reps=[tuple(p.index(a) for p,a in zip(ps,z)) for z in zs]
    rK=[[F(0) for _ in zs] for _ in zs]
    for z,r in enumerate(reps):
        for s,w in zip(states,K[ix[r]]):
            z2=tuple(p[v] for p,v in zip(ps,s));rK[z][iz[z2]]+=w
    n,m=len(states),len(zs)
    U=trace_basis([r+[F(0)]*m for r in K]+[[F(0)]*n+r for r in rK],O+[O[ix[r]] for r in reps])
    for i,s in enumerate(states):assert U[i]==U[n+iz[tuple(p[v] for p,v in zip(ps,s))]]
    return ps

rng=Random(6122026);count=0
for ds in [(2,2),(2,3),(3,3),(2,2,2)]:
    states=list(product(*(range(d) for d in ds)))
    for _ in range(35):
        records=[tuple(rng.randrange(2) for _ in range(d)) for d in ds]
        local=[]
        for d in ds:
            K={}
            for s in states:
                draws=[rng.randrange(d) for _ in range(4)]
                K[s]=tuple(F(draws.count(v),4) for v in range(d))
            local.append(K)
        verify(ds,local,records);count+=1
print('PASS exact trace basis / arbitrary local partitions / original-replacement equivalence:',count)
# Trace equivalence need not imply lumpability: states 0 and 1 have same traces,
# but one transitions into a mixture of two future-predictive classes while
# the other goes to a single distinct mixture state.
rows=[{2:F(1,2),3:F(1,2)},{4:F(1)},{5:F(1)},{6:F(1)},{5:F(1,2),6:F(1,2)},{5:F(1)},{6:F(1)}]
local=[{(i,):tuple(row.get(j,F(0)) for j in range(7)) for i,row in enumerate(rows)}]
ps=verify((7,),local,[(2,2,3,3,3,0,1)])[0]
assert ps[0]==ps[1] and len({ps[2],ps[3],ps[4]})==3
print('PASS non-lumpable trace-equivalence counterexample and replacement')
# Lifted reversible cancellation model in binary scalar field, all original
# two-coordinate states per node; compare full predictive/strong rank spaces.
from check_gsp_v1 import spaces,central,apply
for k in (1,2,3):
    N=k+3;ds=[2]*N
    def update(x):
        r=[(x>>(2*i))&1 for i in range(N)];h=[(x>>(2*i+1))&1 for i in range(N)]
        y=[a^b for a,b in zip(r,h)];c,a,b,*xx=y;u=sum(xx)%2
        yp=[c^a^b,a^u,b^u]+[v^c for v in xx];hp=[a^b for a,b in zip(h,y)]
        return sum(((a^b)|(b<<1))<<(2*i) for i,(a,b) in enumerate(zip(yp,hp)))
    A=[sum(((update(1<<j)>>i)&1)<<j for j in range(2*N)) for i in range(2*N)]
    C=[(3,)]+[(0,)]*(N-1)
    assert central(A,C,ds)==2 and tuple(map(len,spaces(A,C,ds)))==(2,)*N
    assert len({update(x) for x in range(1<<(2*N))})==1<<(2*N)
    for x in range(1<<(2*N)):assert apply(A,x)==update(x)
print('PASS proper lifted recurrent networks: 3 (binary, 4/5/6 nodes)')
