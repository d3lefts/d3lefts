"""Exact independent implementation of finite claims in v5 (author-side, not peer review)."""
from itertools import product
from math import comb
from collections import deque

def pure(L):
    return {sum(int(all((a>>j)&1 for a,j in zip(f,ix)))<<i
                for i,ix in enumerate(product(range(2),repeat=L)))
            for f in product((1,2,3),repeat=L)}

def dist(R,r):
    d=[-1]*(1<<r);d[0]=0;q=deque([0])
    while q:
        x=q.popleft()
        for a in R:
            y=x^a
            if d[y]<0:d[y]=d[x]+1;q.append(y)
    assert min(d)==0
    return d

def main():
    expected=[[1,4],[1,10,16],[1,28,190,256],[1,82,2350,24094,61624,65512,65536]]
    checks=0
    for L in range(1,5):
        r=2**L;n=3**L;R=pure(L);assert len(R)==n
        d=dist(R,r);b=[sum(x<=t for x in d) for t in range(max(d)+1)]
        assert b==expected[L-1]
        b2=sum(x<=2 for x in d)
        assert b2==1+n+n*(n-1-2*L)//2-4*n*comb(L,2)//3
        # Check optimal Fourier measurement normalization for small orders.
        if L<=3:
            for t in range(4):
                B=[x for x in range(1<<r) if d[x]<=t]
                v=[sum((-1)**((u&s).bit_count()&1) for u in B)**2 for s in range(1<<r)]
                assert sum(v)==(1<<r)*len(B) and v[0]==len(B)**2
                checks+=len(v)
        print('L',L,'ball sizes',b)
    miss={i for i,t in enumerate(d) if t>5}
    assert miss=={27581,27606,28086,28123,31134,31207,32407,32489,38782,38889,40569,40679,46701,46811,48491,48598,54891,54973,56173,56246,59257,59294,59774,59799}
    assert {27581,48598,27581^48598}<=miss
    J={i for i in range(65536) if not((i&58602).bit_count()%2 or (i&57980).bit_count()%2)}
    assert len(J)==16384 and not J&miss
    assert not miss&{x^1 for x in miss}
    print('Walsh checks',checks,'shadow certificates',len(J),len(miss),'PASS')
if __name__=='__main__':main()
