"""Exact local weighted telescoping controls, not an independent graph coverage audit."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from random import Random
from math import comb, prod
@lru_cache(None)
def dd(xs):
    # h(t)=t+t^3+t^5: divided difference via independent monomial formula.
    k=len(xs)-1
    def homogeneous(d):
        v=[Q(1)]+[Q(0)]*d
        for x in xs:
            for j in range(1,d+1): v[j]+=x*v[j-1]
        return v[d]
    return sum(homogeneous(m-k) for m in (1,3,5) if m>=k)
def P(x,c): return -1/dd((x,c))
rng=Random(20261206); vals=tuple(map(Q,range(-3,4)))
local=sing=tel=0
for x,y,c in product(vals, repeat=3):
    assert P(x,c)-P(y,c)==(x-y)*P(x,c)*dd((x,y,c))*P(y,c)
    local+=1;sing+=0 in (x,y,c)
for _ in range(1000):
    x,y=rng.choices(vals,k=2)
    factors=[(rng.choice(('v','p')),tuple(rng.choices(vals,k=rng.randint(1,4)))) for j in range(rng.randint(1,12))]
    factors=[(kind, args if kind=='v' else args[:1]) for kind,args in factors]
    def f(kind,args,z): return dd(args+(z,)) if kind=='v' else P(z,args[0])
    X=[f(k,a,x) for k,a in factors]; Y=[f(k,a,y) for k,a in factors]
    ins=[dd(a+(x,y)) if k=='v' else P(x,a[0])*dd((x,y,a[0]))*P(y,a[0]) for k,a in factors]
    assert prod(X)-prod(Y)==(x-y)*sum(prod(X[:i])*v*prod(Y[i+1:]) for i,v in enumerate(ins))
    tel+=1
print(f'{local} exact propagator controls ({sing} contain a zero of h); {tel} exact mixed-product telescoping controls; all passed.')
