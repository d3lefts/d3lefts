"""Exact finite checks of the discrete inequalities and constants used in the lift.
All multidimensional arrays are sparse maps of index tuples to integer numerators.
This is not a continuum verifier. Only Python's standard library is needed.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb
def compositions(total,m):
    if m==1:
        yield (total,)
    else:
        for i in range(total+1):
            for rest in compositions(total-i,m-1): yield (i,)+rest
def conv(x,y):
    out = Counter()
    for i,p in x.items():
        for j,q in y.items():
            if p*q: out[tuple(a+b for a,b in zip(i,j))] += p*q
    return out
def power(p,r):
    c=p
    for _ in range(r-1): c=conv(c,p)
    return c
def trial(d,r,n,M):
    K=r*(n-1)+1
    loc=list(product(range(n),repeat=d))
    arrays=checks=0
    for p in compositions(M,len(loc)):
        mass=dict(zip(loc,p))
        arrays+=1
        c=power(mass,r)
        assert sum(c.values())==M**r
        for w in range(1,K+1):
            windows=product(range(K-w+1),repeat=d)
            high=max(sum(v for k,v in c.items() if all(0<=a-b<w for a,b in zip(k,z))) for z in windows)
            smooth={a:1 for a in product(range(w),repeat=d)}
            assert max(conv(c,smooth).values())==high
            q=conv(mass,smooth)
            qpower=power(q,r)
            assert sum(qpower.values())==(M*w**d)**r
            score=Q(n,w+r-1)**d*Q(high,M**r)
            rho=Q((n+w-1)*(w+r-1),n*w)**d
            lift=Q((n+w-1)**d*max(qpower.values()),(M*w**d)**r)
            assert lift<=rho*score and rho>=1
            if n==1 and w==1: assert lift==1 and score<lift
            checks+=1
    assert arrays==comb(M+n**d-1,n**d-1)
    return arrays,checks
def exact_example():
    # n = 2, w = 1, r = 2. Check the exact grid witness for every M divisible by 3.
    for M in range(3,60,3):
        m=min(Q(max(i*i,2*i*(M-i),(M-i)**2),M*M) for i in range(M+1))
        assert m==Q(4,9)
    assert Q(5,16)<Q(7,22) and Q(1,16)/(2-Q(1,16))==Q(1,31)
    # Signed input of total mass one. At width two the maximum full window is zero.
    c=power({(0,):2,(1,):-1},2)
    assert [c[(i,)] for i in range(3)] == [4,-4,1]
    assert max(c[(i,)]+c[(i+1,)] for i in range(2))==0
    assert max(conv(c,{(0,):1,(1,):1}).values())==4
    # Test the sharper bound and rates algebraically on integer choices of w,n.
    for n in range(1,80):
        for w in range(1,2*n):
            assert Q((n+w-1)*(w+1),n*w)==1+Q(w,n)+Q(n-1,n*w)
if __name__=="__main__":
    assert __debug__
    exact_example()
    trials=[(1,r,n,5) for r in (2,3,4) for n in (1,2,3,4)]
    trials += [(2,2,2,4),(2,3,2,3),(2,2,3,2),(3,2,2,1)]
    result=[trial(*a) for a in trials]
    print("PASS arrays",sum(x for x,_ in result),"window instances",sum(y for _,y in result),
          "including full and boundary windows, grid example, recovery loss and signed controls")
