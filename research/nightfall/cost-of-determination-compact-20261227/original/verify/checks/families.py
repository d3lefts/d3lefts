"""Test the construction by actual purchases and loss of constraints, without asymptotics."""
from itertools import combinations
from math import comb
from fractions import Fraction
from functools import lru_cache
import json

def sets(n,k):
    return (sum(1<<i for i in C) for C in combinations(range(n),k))

def design(n,q,p,r,m):
    t=q-1+r
    h=p-t
    core=(1<<t)-1
    A=(1<<(q-1))-1
    k=t+m*h-(p-q)-1
    a=k-q+1
    small=[core|(((1<<h)-1)<<(t+i*h)) for i in range(m)]
    W=[x<<(q-1) for x in sets(n-q+1,a) if all(((x<<(q-1)) & e) for e in small)]
    large=[((1<<n)-1)^x for x in W]
    assert len(set(large+small))==len(large+small)
    # Count short-level completions by subtracting those missing each petal separately.
    def binom(u,v):
        return comb(u,v) if 0<=v<=u else 0
    extra=sum((-1)**i*comb(m,i)*binom(n-t-i*h,a) for i in range(m+1))
    assert len(W)==comb(n-q+1,a)-binom(n-t,a)+extra
    return k, small, large, [A|x for x in W]

def valid(U,edges,d):
    return all((U&e).bit_count()>=d for e in edges)

def test(n,q,p,r,m):
    k,F,G,private=design(n,q,p,r,m)
    rows=F+G
    for d,answer in [(q,k+1),(p,k+1+p-q)]:
        assert any(valid(U,rows,d) for U in sets(n,answer))
        assert not any(valid(U,rows,d) for U in sets(n,answer-1))
    assert not any(valid(U,F,p) for U in sets(n,k+p-q))
    for j,U in enumerate(private):
        # D_X fails iff X is contained. An equal-size outside trace leaves exactly one choice.
        assert U.bit_count()==k and valid(U,F,q) and (U&G[j]).bit_count()==q-1
        if len(G)<=250:
            assert valid(U,G[:j]+G[j+1:],q)
    return len(G)

checked=private=0
for n in range(5,14):
    for q in range(1,5):
        for p in range(q+1,min(n,8)+1):
            for r in range(1,p-q+1):
                t=q+r-1
                for m in range(2,(n-t)//(p-t)+1):
                    private+=test(n,q,p,r,m)
                    checked+=1
print("direct designs",checked,"private failures",private)
# Check the transition by exact maximization without adjacent comparisons.
for d in range(1,401):
    vals={r:Fraction((d+1-r)*(2**r-1),2**r) for r in range(1,d+1)}
    top=max(vals.values())
    opt=[r for r in vals if vals[r]==top]
    pred=[r for r in vals if (r==1 or 2**r+r-3<=d) and d<=2**(r+1)+r-2]
    assert opt==pred
    if d<=5 or len(opt)>1: print("jump",d,"optimizers",*opt,"coefficient at q=1",2*max(vals.values()))
# Exact tiny price proofs using a minimum cover over failed purchases.
def minimum(n,rows,k,d):
    bad=list(sets(n,k))
    masks=[sum(1<<i for i,U in enumerate(bad) if (U&e).bit_count()<d) for e in rows]
    options=[{v for v in masks if v>>i&1} for i in range(len(bad))]
    assert all(options)
    left=(1<<len(bad))-1
    compulsory={next(iter(o)) for o in options if len(o)==1}
    for v in compulsory:left &= ~v
    @lru_cache(None)
    def cover(left,h):
        if not left:return True
        if h==0 or max((left&m).bit_count() for m in masks)*h<left.bit_count():return False
        os=min((v for i,v in enumerate(options) if left>>i&1),key=len)
        return any(cover(left & ~v,h-1) for v in sorted(os,key=lambda u:-(left&u).bit_count()))
    return len(compulsory)+next(h for h in range(len(rows)+1) if cover(left,h))
for args in [(7,1,2,1,3),(9,3,4,1,3),(9,1,5,2,2),(10,2,6,2,2),(10,1,4,1,2),(10,1,4,2,3)]:
    n,q,p,r,m=args
    k,F,G,private=design(*args)
    a=minimum(n,F+G,k,q)
    b=minimum(n,F+G,k+p-q,p)
    assert a>=len(G) and b<=m
    print("parameters",*args,"prices",k+1,k+1+p-q,"proofs",a,b)
