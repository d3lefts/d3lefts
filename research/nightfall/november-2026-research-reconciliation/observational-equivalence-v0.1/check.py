#!/usr/bin/env python3
"""Exact finite checks, not a proof or independent review. Python stdlib only."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from math import prod

# RM(1,3), the extended Hamming [8,4,4] self-dual code.
points=list(product(range(2),repeat=3))
C={tuple((a[0]+sum(x*y for x,y in zip(a[1:],p)))%2 for p in points) for a in product(range(2),repeat=4)}
U=list(product(range(2),repeat=8))
D=lambda x,y:sum(a!=b for a,b in zip(x,y))
dmin=min(D(x,y) for x,y in combinations(C,2))
# Independent dual computed by all orthogonality constraints, not assuming self-duality.
dual={x for x in U if all(sum(a*b for a,b in zip(x,y))%2==0 for y in C)}
assert len(C)==len(dual)==16 and dmin==4 and min(sum(x) for x in dual if any(x))==4
assert C==dual
count=0
for k in range(4):
    for S in combinations(range(8),k):
        counts={tuple(x[i] for i in S):0 for x in U}
        for x in C:counts[tuple(x[i] for i in S)]+=1
        assert set(counts.values())=={16//(2**k)} and len(counts)==2**k
        count+=1
print('code: [8,4,4], dual distance 4; exact marginal subsets:',count)

rng=Random(20261128)
def mean(xs,fn):return sum(map(fn,xs),F(0))/len(xs)
def rand_tree(depth):
    if depth==0:return F(rng.randint(0,8),8)
    return (rng.randrange(8),rand_tree(depth-1),rand_tree(depth-1))
def evaluate(t,x):return t if isinstance(t,F) else evaluate(t[1+x[t[0]]],x)
for _ in range(200):
    a=[rng.randint(-5,5) for i in range(8)]; den=max(1,sum(map(abs,a)))
    def f(x):return F(1,2)+F(sum(w*(2*v-1) for w,v in zip(a,x)),2*den)
    t=rand_tree(2)
    assert mean(C,lambda x:(f(x)-evaluate(t,x))**2)==mean(U,lambda x:(f(x)-evaluate(t,x))**2)
S=[i for i,v in enumerate(min((z for z in dual if sum(z)==4))) if v]
chi=lambda x,J:(-1)**sum(x[i] for i in J)
f=lambda x:F(1+chi(x,S[:1]),2)
t=lambda x:F(1+chi(x,S[1:]),2)
assert mean(C,lambda x:(f(x)-t(x))**2)==0
assert mean(U,lambda x:(f(x)-t(x))**2)==F(1,2)
print('risk transfer: 200 exact adaptive depth-2 tests; depth-3 boundary witness 0 versus 1/2')

# Exact finite-product bounded-differences check. Each instance uses independent
# Bernoulli latents, arbitrary Boolean truth tables, and a known target code.
# Compare variance via independent-pair formula and coordinate conditional variance.
C=sorted(C); L=list(product(range(2),repeat=4)); trials=0; partitions=0
for case in range(100):
    probs=[F(rng.randint(1,7),8) for _ in range(4)]
    weights={z:prod(p if v else 1-p for p,v in zip(probs,z)) for z in L}
    deps=[tuple(sorted(rng.sample(range(4),rng.randint(0,2)))) for _ in range(8)]
    tables=[{v:rng.randrange(2) for v in product(range(2),repeat=len(J))} for J in deps]
    out={z:tuple(tab[tuple(z[j] for j in J)] for J,tab in zip(deps,tables)) for z in L}
    counts=[sum(j in J for J in deps) for j in range(4)]
    for fixed in [(), (max(range(4),key=lambda j:counts[j]),)]:
        free=[j for j in range(4) if j not in fixed]; ss=sum(counts[j]**2 for j in free)
        for val in product(range(2),repeat=len(fixed)):
            slab=[z for z in L if tuple(z[j] for j in fixed)==val]
            total=sum(weights[z] for z in slab); w={z:weights[z]/total for z in slab}
            pc={c:sum((w[z] for z in slab if out[z]==c),F(0)) for c in C}; p=sum(pc.values()); mx=max(pc.values())
            assert p*p-sum(v*v for v in pc.values())<=F(ss,16)
            assert (p-mx)**2<=F(ss,16)
            trials+=1
            for _ in range(5):
                A={c for c in C if rng.randrange(2)}; B=set(C)-A
                if not A or not B:continue
                g={z:min(D(out[z],c) for c in A) for z in slab}
                var=sum(w[z]*g[z]**2 for z in slab)-sum(w[z]*g[z] for z in slab)**2
                es=F(0)
                for j in free:
                    for z in slab:
                        if z[j]:continue
                        zz=z[:j]+(1,)+z[j+1:]
                        es+=(w[z]+w[zz])*probs[j]*(1-probs[j])*(g[z]-g[zz])**2
                pa=sum(pc[c] for c in A); pb=sum(pc[c] for c in B)
                assert 16*pa*pb<=var<=es<=F(ss,4)
                partitions+=1
print('conditional product checks:',trials,'; exact variance / Efron-Stein / partition checks:',partitions)
print('PASS (finite author-side checks only)')
