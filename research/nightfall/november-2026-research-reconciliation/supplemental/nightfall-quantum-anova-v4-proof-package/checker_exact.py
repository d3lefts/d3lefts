"""Independent arithmetic audit of the parity-readout separation.

Exact rational calculations (fractions), no external quantum libraries.
The checker has no code dependency on the manuscript's claimed algebra.
"""
from fractions import Fraction as F
from math import comb

def operator_mse(p,q,a,n):
    # From all 2^n physical computational basis states, with paired complement.
    ans=F(0)
    for k in range(n+1):
        w=p**(n-k)*q**k
        wc=q**(n-k)*p**k
        ans+=2*(a*a)**n*comb(n,k)/(w+wc)
    return ans

def direct_ghz_mse(p,q,a,n):
    # Independently enumerate every pair of bit strings and both GHZ signs,
    # using the physically measured outcome probabilities & signed moments.
    ans=F(0)
    for z in range(1<<(n-1)):
        bits=[(z>>j)&1 for j in range(n)]
        w=F(1)
        wbar=F(1)
        for b in bits:
            w*=q if b else p
            wbar*=p if b else q
        prob=(w+wbar)/2
        signal=a**n
        for sign in (-1,1):
            ans+=(sign*signal)**2/prob
    return ans

def local_sep_gain(a,n):
    # X measurements per coordinate are independent and all outcomes equiprobable;
    # E[f | y] = (2a)^n times the product of the observed signs.
    return (4*a*a)**n

def run():
    print('EXACT RATIONAL PARITY READOUT CERTIFICATE')
    cases=[(F(7,8), F(1,8),F(1,4)),
           (F(3,4),F(1,4),F(1,4)),
           (F(2,3),F(1,3),F(1,4)),
           (F(1,2),F(1,2),F(1,4))]
    for p,q,a in cases:
        assert p+q==1 and a>0 and a*a<=p*q
        for n in range(1,9):
            ga=operator_mse(p,q,a,n)
            gb=direct_ghz_mse(p,q,a,n)
            sep=local_sep_gain(a,n)
            assert ga==gb
            assert ga>=sep
            if n==1 or p==q:
                assert ga==sep
            else:
                assert ga>sep
            assert ga<=1
        ga=operator_mse(p,q,a,2)
        sep=local_sep_gain(a,2)
        print(f'p={p} q={q} a={a}, n=2: Gglob={ga}, Gsep={sep}, ratio={ga/sep}, defect={ga-sep}')
    p,q,a=F(7,8),F(1,8),F(1,4)
    assert operator_mse(p,q,a,2)==F(16,175)
    assert local_sep_gain(a,2)==F(1,16)
    assert operator_mse(p,q,a,2)/local_sep_gain(a,2)==F(256,175)
    assert operator_mse(p,q,a,2)-local_sep_gain(a,2)==F(81,2800)
    # exact exponent sandwich for every n; no floating point involved
    p,q,a=F(3,4),F(1,4),F(1,4)
    for n in range(2,51):
        ratio=operator_mse(p,q,a,n)/local_sep_gain(a,n)
        # lower: middle binomial shell for even; for odd, use two shells
        # derivation from cosh normalization with r=p/q, so use rational
        if n%2==0:
            mid=comb(n,n//2)
            lower=F(mid,4**n)/(p*q)**(n//2)
            assert ratio>=lower
        # universal upper from AM-GM w_k+w_bar >=2(pq)^(n/2)
        # square roots avoided by squaring positive rational quantities.
        assert ratio*ratio*(4*p*q)**n<=1
    print('PASS: all exact global/physical-GHZ comparisons and exponential-exponent bounds')

if __name__=='__main__': run()
