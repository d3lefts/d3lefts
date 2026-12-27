"""Exact finite replay: independent GF(8) arithmetic, block marginals, event bound."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
from random import Random

def mul(a,b):
    v=0
    while b:
        if b&1: v^=a
        b>>=1; a<<=1
        if a&8: a^=0b1011
    return v

def code(x):
    v=tuple((x>>i)&1 for i in range(3))
    return v+(sum(v)%2,)

C=[code(x) for x in range(8)]
assert min(sum(a!=b for a,b in zip(x,y)) for x,y in combinations(C,2))==2
# b=r=1, ell=4, D=2: exact heavy support cardinality <=4.
# Affine GF(8) evaluations give 8 pairwise independent uniform blocks.
rows=[tuple(mul(a,x)^b for x in range(8)) for a,b in product(range(8),repeat=2)]
for i,j in combinations(range(8),2):
    assert Counter((row[i],row[j]) for row in rows)==Counter({p:1 for p in product(range(8),repeat=2)})
# Stress arbitrary mode sets, including unequal and empty sets.
rng=Random(20261128)
for _ in range(5000):
    sets=[set(rng.sample(range(8),rng.randrange(5))) for i in range(8)]
    counts=[sum(x in s for x,s in zip(row,sets)) for row in rows]
    mean=F(sum(counts),64)
    variance=sum((F(x)-mean)**2 for x in counts)/64
    ps=[F(len(s),8) for s in sets]
    assert mean==sum(ps)
    assert variance==sum(p*(1-p) for p in ps)
    assert F(counts.count(8),64)<=F(1,8)
    for a in [F(1,4),F(1,2),F(3,4),F(1)]:
        # Generic product-reference event bound when threshold exceeds mean.
        if 8*a>mean:
            assert F(sum(x>=8*a for x in counts),64)<=variance/(8*a-mean)**2
# Check the polynomial construction's 3-wise independence for quadratic GF(8) evaluations.
rows3=[tuple(mul(mul(a,x),x)^mul(b,x)^c for x in range(8)) for a,b,c in product(range(8),repeat=3)]
for inds in combinations(range(8),3):
    assert len(Counter(tuple(row[i] for i in inds) for row in rows3))==512
print('PASS: even parity [4,3,2] code; 28 exact pair marginals; 5,000 exact event/variance tests; 56 exact triple marginals.')
print('Scope: finite illustration of proof ingredients only; no independent review or asymptotic certification.')
# Simplex code: independently enumerate all candidate sign patterns for h=3
# and check that the triple constraints characterize the code exactly.
h=3; n=(1<<h)-1
simplex={tuple((s&u).bit_count()%2 for u in range(1,n+1)) for s in range(1<<h)}
triples=[(u-1,v-1,(u^v)-1) for u,v in combinations(range(1,n+1),2)]
solutions={x for x in product(range(2),repeat=n) if all(x[i]^x[j]^x[k]==0 for i,j,k in triples)}
assert solutions==simplex
assert min(sum(a!=b for a,b in zip(x,y)) for x,y in combinations(simplex,2))==4
for i in range(n): assert sum(x[i] for x in simplex)==4
print('PASS: [7,3,4] simplex code; all 128 bit strings checked against triple constraints; exact support equality and balanced marginals.')
