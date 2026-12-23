from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from collections import defaultdict, Counter
from functools import lru_cache
from math import prod
rng=Random(261130)

def sub(S):
    return [t for j in range(len(S)+1) for t in combinations(S,j)]
def xor(rows,S):
    a=0
    for i in S: a ^= rows[i]
    return a
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sq(a): return dot(a,a)
def ev(P,x,r):
    return tuple(sum(v[j]*prod(x[i] for i in S) for S,v in P.items()) for j in range(r))

def run():
    fiber_checks=point_checks=rank_checks=0
    for _ in range(120):
        n=rng.randrange(3,8); r=rng.randrange(1,5); d=rng.randrange(1, min(n,3)+1)
        rows=rng.sample(range(1,16),n)
        supports=[S for S in sub(tuple(range(n))) if len(S)<=d]
        P0={S:tuple(Q(rng.randrange(-3,4)) for j in range(r)) for S in supports}
        scale=max(1,sum(sum(abs(c) for c in v) for v in P0.values()))
        P={S:tuple(c/scale for c in v) for S,v in P0.items()}
        # Independently implement the descending nullity operator via its
        # equivalent absorbing recursion on proper same-XOR sub-supports.
        @lru_cache(None)
        def reduce(S):
            smaller=[T for T in sub(S) if T!=S and xor(rows,T)==xor(rows,S)]
            if not smaller: return {S:Q(1)}
            out=defaultdict(Q)
            for T in smaller:
                for U,w in reduce(T).items(): out[U]+=w/len(smaller)
            return dict(out)
        G0=defaultdict(lambda:[Q(0)]*r)
        for S,v in P.items():
            for T,w in reduce(S).items():
                for j in range(r): G0[T][j]+=w*v[j]
        G={S:tuple(v) for S,v in G0.items()}
        K=max(Counter(xor(rows,S) for S in supports if len(reduce(S))==1 and S in reduce(S)).values())
        xs=[tuple((-1)**((s&a).bit_count()%2) for a in rows) for s in range(16)]
        fs=[ev(P,x,r) for x in xs]
        assert all(ev(G,x,r)==f for x,f in zip(xs,fs))
        assert all(sq(f)<=1 for f in fs)
        order=sorted(range(n),key=lambda i:sum(sq(v) for S,v in G.items() if i in S),reverse=True)
        for q in range(n+1):
            J=set(order[:q]); GJ={S:v for S,v in G.items() if set(S)<=J}
            tail=sum(sq(v) for S,v in G.items() if not set(S)<=J)
            gs=[ev(GJ,x,r) for x in xs]
            loss=sum(sq(tuple(a-b for a,b in zip(f,g))) for f,g in zip(fs,gs))/len(xs)
            assert loss<=K*tail; fiber_checks+=1
            for f,g in zip(fs,gs):
                assert (sq(f)-min(Q(1),sq(g)))**2<=4*sq(tuple(a-b for a,b in zip(f,g)));point_checks+=1
            k=rng.randrange(r+1)
            mu=tuple(sum(f[j] for f in fs)/len(fs) for j in range(r))
            tau=Q(sum(sum((f[j]-mu[j])**2 for j in range(k,r)) for f in fs),len(fs))
            projloss=Q(sum(sum((f[j]-g[j])**2 for j in range(k)) for f,g in zip(fs,gs)),len(fs))
            newloss=sum(sum((f[j]-(g[j] if j<k else mu[j]))**2 for j in range(r)) for f,g in zip(fs,gs))/len(fs)
            assert newloss==tau+projloss;rank_checks+=1
    top_checks=0
    for _ in range(1000):
        vals=sorted([Q(rng.randrange(20),rng.randrange(1,10)) for _ in range(rng.randrange(2,20))],reverse=True)
        gamma=sum(vals)
        for q in range(1,len(vals)+1):
            assert sum(x*x for x in vals[q:])<=gamma*gamma/(4*q);top_checks+=1
    print('exact fiber risk checks:',fiber_checks,'pointwise acceptance checks:',point_checks,'orthogonal tail checks:',rank_checks,'top-q inequalities:',top_checks)
if __name__=='__main__': run()
