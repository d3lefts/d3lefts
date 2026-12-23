"""Exact author-side rank-ball audit; not a proof or independent review."""
from itertools import product
from fractions import Fraction
from math import comb

def pure(L):
    return {sum((all((a>>j)&1 for a,j in zip(f,ix)))<<i
                for i,ix in enumerate(product(range(2), repeat=L)))
            for f in product((1,2,3),repeat=L)}

def ball(R,t):
    out={0}
    for _ in range(t):
        out |= {a^b for a in out for b in R}
    return out

def main():
    for L in range(1,5):
        R=pure(L); M=2**(2**L); n=3**L
        assert len(R)==n
        B={0}; sizes=[1]
        while len(B)<M:
            B |= {a^b for a in B for b in R}
            sizes.append(len(B))
        R2=n*(n-1-2*L)//2-4*n*comb(L,2)//3
        assert len(ball(R,2))==1+n+R2
        assert len({0}|R|{a^b for a in R for b in R})==len(ball(R,2))
        print(L, sizes, 'Pq2=',Fraction(len(ball(R,2)),M), 'rank2=',R2)
    checks=0
    for L in range(1,4):
        R=pure(L); M=2**(2**L)
        for t in range(4):
            B=ball(R,t); b=len(B)
            numer=[sum((-1)**((z&s).bit_count()%2) for z in B)**2
                   for s in range(M)]
            assert sum(numer)==M*b and numer[0]==b*b
            assert all(x<=b*b for x in numer)
            checks+=M
    print('exact measurement outcome checks',checks)
    R=pure(2); assert len(ball(R,3))==16
    R=pure(4); M=65536; B=ball(R,5)
    u=next(x for x in range(M) if x not in B)
    for k in (3,4,5):
        assert u not in ball(R,k)
    print('shadow negative control rank-6 frequency',u)

if __name__=='__main__':
    main()
