"""Integer tests in orbit sums. No interpolation coordinates used."""
from itertools import combinations, combinations_with_replacement as multisets, permutations
from math import comb, gcd
from collections import Counter

def rank(rows):
    B={}
    for vec in rows:
        v=dict(vec)
        while v:
            a=min(v)
            if a not in B:
                B[a]=v
                break
            w=B[a]
            u,v0=w[a],v[a]
            v={k:u*v.get(k,0)-v0*w.get(k,0) for k in v.keys()|w.keys()}
            v={k:z for k,z in v.items() if z}
            if v:
                c=gcd(*v.values())
                v={k:z//c for k,z in v.items()}
    return len(B)

def orbit(K,d,pats):
    for exp in multisets(range(K+1),d):
        yield Counter((k,sum(v[:k]),sum(v[k:])) for v in set(permutations(exp)) for k in pats)
def lemmas():
    for K in range(3,11):
        r=rank(orbit(K,3,[2]))
        s=rank(orbit(K,4,[2]))
        t=rank(orbit(K,4,[2,3]))
        assert r==(2*K+1)*(K+1)-(3*K-1)
        assert s==comb(2*K+2,2)
        assert t-s==(3*K-2)*(K-2)
        print('K, cubic, paired quartic, residual triple',K,r,s,t-s)

def local(p,X):
    # Dual spanning argument on page 3 as simultaneous value constraints.
    # Global variables are coefficients of symmetric H, auxiliary ones are
    # polynomials in the product, one per subset.
    rows=[]
    for l,S in enumerate(combinations(X,p-1)):
        for s,t in multisets(S,2):
            v={(0,i,j):s**i*t**j+(s**j*t**i if i!=j else 0) for i,j in multisets(range(p),2)}
            v.update({(1,l,j):-(s*t)**j for j in range(p)})
            rows.append({a:b for a,b in v.items() if b})
    variables=comb(p+1,2)+p*comb(len(X),p-1)
    got=variables-rank(rows)
    assert got==p
    return got

if __name__=='__main__':
    lemmas()
    for p in range(4,10):
        n=max(5,p)
        for X in [tuple(2**i for i in range(n)), tuple((-1)**i*(i+1) for i in range(n))]:
            print('p, pool, annihilator dimension',p,X,local(p,X))
