"""Exact finite-output reduction: enumerate Bob's equality partition of X rows.
For a fixed f with n outputs, Bob can depend only on those n X bits.
Every possible Bob map is, up to coordinates of Y, a partition of the 2**n rows.
Condition on the independent fair signs for Bob's distinct outputs; Alice's
optimal response maximizes the sum of products over her n positions.
No author code/data is imported.
"""
from fractions import Fraction
from itertools import product

def partitions(m):
    def rec(p,k):
        if len(p)==m:
            yield p,k;return
        for i in range(k+1):
            yield from rec(p+(i,),max(k,i+1))
    yield from rec((0,),1)
def exact(n):
    m=2**n
    X=list(product((-1,1),repeat=n))
    best=Fraction(-1);witness=None;counts=0
    for P,k in partitions(m):
        counts+=1
        # sum disaggregated signed X coefficients over each of Bob's blocks
        V=[[sum(X[x][j] for x in range(m) if P[x]==z) for j in range(n)] for z in range(k)]
        total=sum(max(sum(y[z]*V[z][j] for z in range(k)) for j in range(n)) for y in product((-1,1),repeat=k))
        v=Fraction(1,4)*(1+Fraction(total,m*(2**k)))
        if v>best:best=v;witness=P
    return best,counts,witness

# Recompute the mixed-block cyclic strategy's recurrence without using data.
def choose(X,step):
    return next((i for i in range(3) if X[i]==1 and X[(i+step)%3]==-1),None)
triples=list(product((-1,1),repeat=3))
s=0; recurse=0
for X,Y in product(triples,repeat=2):
    a,b=choose(Y,1),choose(X,-1)
    if a is None and b is None:recurse+=1
    elif a is not None and b is not None:s+=X[a]*Y[b]
assert Fraction(s,64-recurse)==Fraction(2,5)
print('Cyclic lower bound:',Fraction(1,4)*(1+Fraction(s,64-recurse)))
for n,target in [(1,Fraction(1,4)),(2,Fraction(5,16)),(3,Fraction(11,32))]:
    v,c,p=exact(n)
    assert v==target,(n,v)
    print('output positions',n,'partitions',c,'exact maximum',v,'witness',p)
