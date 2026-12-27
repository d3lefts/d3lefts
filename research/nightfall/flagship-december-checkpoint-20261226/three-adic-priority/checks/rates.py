"""Rational brackets for the two shared-seed coding bounds. Standard library only."""
import math

N = 100_000
def sign(k,lower):
    # e = k/N. Clear logarithms by raising the entropy relation to power 3N or N.
    a = N**N
    b = k**k * (N-k)**(N-k)
    if lower:
        # 3h(e) + e(log(3)+log(2)/3) - log(2)
        num, den = a**9 * 3**(3*k) * 2**k, b**9 * 2**(3*N)
    else:
        # h(e) + e log(17) - log(2)
        num, den = a*17**k, b * 2**N
    return (num > den) - (num < den)

def approx(lower):
    # A non-authoritative search for the two integers needed by the exact test.
    lo,hi=0.,0.5
    for _ in range(38):
        x=(lo+hi)/2
        h=-x*math.log(x)-(1-x)*math.log1p(-x)
        y=3*h+x*(math.log(3)+math.log(2)/3) if lower else h+x*math.log(17)
        if y>math.log(2):hi=x
        else:lo=x
    return int(lo*N)
if __name__=='__main__':
    for lower in (True,False):
        k=approx(lower)
        if not (0<k<k+1<N//2 and sign(k,lower)==-1 and sign(k+1,lower)==1):
            raise ArithmeticError("Uncertified bracket")
        print('converse' if lower else 'achievability',k,'/',N,'< root <',k+1,'/',N,
              'PASS exact integer comparisons')

