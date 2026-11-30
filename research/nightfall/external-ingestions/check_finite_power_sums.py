#!/usr/bin/env python3
"""Exact finite-grid controls for Fejer power-sum certificate; not a proof by testing."""
from fractions import Fraction as Q
from itertools import product


def require(ok, label):
    if not ok:
        raise ValueError(label)


def mul(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def power(z, n):
    out = (Q(1), Q(0))
    for _ in range(n):
        out = mul(out, z)
    return out


def check(zs):
    m = len(zs)
    N = 2*m-1
    moments = [tuple(map(sum, zip(*(power(z,n) for z in zs))))
               for n in range(1,N+1)]
    weighted = sum(Q(N+1-n,N+1)*x for n,(x,y) in enumerate(moments,1))
    require(2*weighted >= N+1-m, 'Fejer lower bound')
    require(max(x*x+y*y for x,y in moments) >= Q(N+1-m,N)**2,
            'normalized maximum lower bound')


def main():
    grid = [(Q(a,2),Q(b,2)) for a in range(-2,3) for b in range(-2,3)
            if a*a+b*b <= 4]
    counts = []
    for m in range(1,5):
        count = 0
        for tail in product(grid, repeat=m-1):
            check(((Q(1),Q(0)),)+tail)
            count += 1
        counts.append(count)
    require(counts == [1,13,169,2197], 'coverage')
    require(power((Q(2),Q(0)),1)[0]+power((Q(-2),Q(0)),1)[0] == 0,
            'first moment alone cannot detect radius')
    require(all(power((Q(2),Q(0)),n)[0]-power((Q(2),Q(0)),n)[0] == 0
                for n in range(1,8)), 'signed cancellation')
    print('PASS:', sum(counts), 'exact ordered tuples;', counts)


if __name__ == '__main__':
    main()
