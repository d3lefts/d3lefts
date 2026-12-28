"""Independent small tests for geometry, finite windows and verification capacity."""
from itertools import combinations,product
from math import comb
from fractions import Fraction as Q
from collections import Counter
def tensor(depth):
    columns=[1]
    for i in range(depth):
        n=2**i
        columns=[v for a in columns for v in (a,a<<n,a^(a<<n))]
    assert len(set(columns))==3**depth
    labels=list(product(range(3),repeat=depth))
    triples=0
    for i,j,k in combinations(range(len(columns)),3):
        z=columns[i]^columns[j]^columns[k]
        line=sum(len(set(v))>1 for v in zip(labels[i],labels[j],labels[k]))==1
        assert (z==0)==line
        triples+=1
    weights=Counter()
    for x in range(1,1<<(2**depth)):
        w=sum((x&a).bit_count()%2 for a in columns)
        weights[w]+=1
    assert min(weights)==2**depth and max(weights)==2*3**(depth-1)
    print("depth",depth,"triples",triples,"words",sum(weights.values()),"weight range",min(weights),max(weights))
for depth in (2,3,4):tensor(depth)

def convolution(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):out[i+j]+=u*v
    return out
def power(p,r):
    a=[1]
    for i in range(r):a=convolution(p,a)
    return a
def window(p,r,w):
    c=power(p,r)
    return Q(len(p)*max(sum(c[i:i+w]) for i in range(len(c)-w+1)),(w+r-1)*sum(p)**r)
tests=0
for n in range(1,6):
    for p in product(range(3),repeat=n):
        if sum(p)==0:continue
        for r in range(2,5):
            K=r*(n-1)+1
            for w in range(1,K+1):
                q=convolution(p,[1]*w)
                N=len(q)
                rho=Q(N*(w+r-1),n*w)
                assert Q(N*max(power(q,r)),sum(q)**r)<=rho*window(p,r,w)
                tests+=1
print('window norm tests',tests)
assert max(sum(a[i:i+2]) for a in [power([2,-1],2)] for i in [0,1])==0
assert power([2,-1],2)[0]==4
print('signed boundary counterexample confirmed')
tests=0
for R in range(1,5):
    for ds in product(range(5),repeat=R):
        split=[(j+1)%4 for j in range(R)]
        for C in range(R,2*R+1):
            actual=min(sum(ds[i] if bit else split[i] for i,bit in enumerate(bits)) for bits in product([0,1],repeat=R) if 2*R-sum(bits)<=C)
            diffs=sorted(y-x for x,y in zip(split,ds))
            pred=sum(split)+min(sum(diffs[:k]) for k in range(2*R-C,R+1))
            assert pred==actual
            tests+=1
print("capacity tests",tests)

