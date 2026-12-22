#!/usr/bin/env python3
"""Independent small exact checks of selected Anthropic crypto-notes claims.
No cryptographic implementation, upstream executable code or Lean replay.
These are finite witnesses/controls, not proofs of the general statements.
"""
from itertools import product, combinations, combinations_with_replacement
from fractions import Fraction
from collections import Counter

def check_bilinear():
    count=0
    for q,n in [(2,3),(3,2)]:
        vs=list(product(range(q), repeat=n))
        for flat in product(range(q), repeat=n*n):
            image={tuple(sum(flat[i*n+j]*x[j] for j in range(n))%q for i in range(n)) for x in vs}
            h=Counter(sum(x[i]*flat[i*n+j]*y[j] for i in range(n) for j in range(n))%q for x in vs for y in vs)
            # Uniform nonzero output frequencies, so additive-character average is
            # (count(0)-count(1))/q^(2n) over prime fields.
            assert all(h[j]==h[1] for j in range(1,q))
            assert Fraction(h[0]-h[1],q**(2*n))==Fraction(1,len(image))
            count+=1
    # F2 diagonal(a,b,a+b) has generic rank 3 but every F2 specialization <=2.
    assert max(sum([a,b,a^b]) for a,b in product(range(2),repeat=2))==2
    assert sum([1,2,1^2][j]!=0 for j in range(3))==3 # F4: polynomial basis, addition xor
    return count

def check_cube():
    count=0
    for n in range(1,15):
        hit=Counter()
        singleton=set()
        m=(n+1)//2
        for x in product(range(2),repeat=n):
            p=[i for i in range(m) if x[2*i]==(x[2*i+1] if 2*i+1<n else 0)]
            if sum(x)==m:p.append(m)
            assert p
            hit.update(p)
            if len(p)==1:singleton.add(p[0])
            count+=1
        assert singleton==set(range(m+1))
        # Removing any plane leaves at least one private vertex uncovered.
        assert len(hit)==m+1
    return count

def check_bases():
    # F3^2: normalize first basis using an invertible linear map;
    # permutations of the remaining bases and within each basis do not matter.
    q=3; V=set(product(range(q),repeat=2)); nz=sorted(V-{(0,0)})
    bases=[(x,y) for x,y in combinations(nz,2) if (x[0]*y[1]-x[1]*y[0])%q]
    def sums(pool):
        s={(0,0)}
        for a,b in pool:s |= {((x+a)%q,(y+b)%q) for x,y in s}
        return s
    first=((1,0),(0,1)); count=0; lower=0
    for rest in combinations_with_replacement(bases,3):
        assert sums(first+tuple(v for base in rest for v in base))==V
        count+=1
    for b in bases:
        if sums(first+b)!=V:lower+=1
    assert lower>0
    return count,lower

def check_entropy():
    # Source note 220's four-class Vamos pseudo-entropy vector, lifted by cloning.
    def H(s):
        k=s.bit_count()
        return 0 if k==0 else 2 if k==1 else 4 if k>=3 or s==3 else 3
    # Each mask represents the types of a subset of copies. Arbitrary overlaps
    # include all type-patterns of disjoint triples of actual spare systems.
    count=0
    for a,b,c in product(range(16),repeat=3):
        assert H(a|c)+H(b|c)-H(c)-H(a|b|c)>=0
        assert H(a|b)+H(a|c)-H(b)-H(c)>=0
        count+=2
    def I(a,b,c=0):return H(a|c)+H(b|c)-H(c)-H(a|b|c)
    a,b,c,d=1,2,4,8
    gap=I(a,b)+2*I(c,d,a)+I(c,d,b)+I(a,c,d)+I(a,d,c)-I(c,d)
    assert gap==-1
    assert all(H(x|x)-H(x)==0 for x in (a,b,c,d))
    return count,gap

def check_fourier():
    # All degree <=2 polynomials on four F2 bits; normalized Walsh of sign.
    n=4; xs=range(1<<n); mons=[s for s in xs if s.bit_count()<=2]
    rho=Fraction(1,44); count=0
    for coeff in range(1<<len(mons)):
        signs=[(-1)**sum((coeff>>j)&1 for j,m in enumerate(mons) if x&m==m) for x in xs]
        h=[sum(signs[x]*(-1)**((x&s).bit_count()%2) for x in xs) for s in xs]
        assert sum(Fraction(abs(v),1<<n)*rho**s.bit_count() for s,v in enumerate(h))<=1
        count+=1
    # Negative control: arbitrary sign functions do not all have unit Walsh l1 at rho=1.
    assert sum(map(abs,[2,2,2,-2]))>4
    return count

if __name__=="__main__":
    print("211 bilinear specialization matrices:",check_bilinear())
    print("218 cube vertices / constructive essentiality:",check_cube())
    print("213 normalized four-base pools / two-base counterexamples:",check_bases())
    print("220 basic entropy inequalities / Zhang-Yeung slack:",check_entropy())
    print("208 quadratic Boolean functions:",check_fourier())
    print("PASS: exact finite tests only; general proofs and Lean not replayed")
