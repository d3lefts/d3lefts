#!/usr/bin/env python3
"""Independent exact check of the Cycle 002 certificate ceiling.
Does not import Cycle 001 formula code.
"""
def minimum_potential(q,h,k,t):
    L=1+(q-1)//h
    return min(q**(k-r)*((h**(r-1)+L**(t-r)-1)//L**(t-r)) for r in range(1,min(k,t)+1))

def audit(q,h,k):
    L=1+(q-1)//h
    m=k+(k//2)-1
    premise=h**(k-1)<=L**(m-k)
    capacities=[L**(m-t) for t in range(1,m+1)]
    potentials=[minimum_potential(q,h,k,t) for t in range(1,m+1)]
    if premise:
        assert all(a<=b for a,b in zip(potentials,capacities)),(q,h,k)
    return premise,any(a>b for a,b in zip(potentials,capacities))

if __name__=='__main__':
    for q, h, end in [(9,2,80),(25,2,30)]:
        for k in range(2,end+1):
            premise,found=audit(q,h,k)
            if q==9:
                expected=(k%2==0 and k>=10) or (k%2==1 and k>=17)
                assert premise==expected,(k,premise,expected)
                if premise: assert not found
    assert 2**14>5**6
    print('PASS: exact certificate ceiling, all t, Q9 k2..80 and Q25 k2..30')
    print('GF9 square model: no rank-phase optimality certificate for even k>=10 or odd k>=17')
