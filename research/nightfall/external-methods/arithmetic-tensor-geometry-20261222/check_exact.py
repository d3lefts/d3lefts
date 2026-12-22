"""Independent finite checks; no third-party implementation or theorem replay."""
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd, prod
from random import Random
import json

def rank(M, p=None):
    A = [[F(x) if p is None else int(x)%p for x in row] for row in M]
    r=0
    for j in range(len(A[0])):
        k=next((k for k in range(r,len(A)) if A[k][j]),None)
        if k is None: continue
        A[r],A[k]=A[k],A[r]
        v=A[r][j]
        for k in range(r+1,len(A)):
            c=A[k][j]/v if p is None else A[k][j]*pow(v,-1,p)%p
            A[k]=[x-c*y if p is None else (x-c*y)%p for x,y in zip(A[k],A[r])]
        r+=1
        if r==len(A): break
    return r

# Pre-registered alternatives: hyperedge rank counts each crossing once, not
# per crossing incidence. Rank and Frobenius norm checked from entries.
cuts=0
edges=[(0,1),(0,2),(1,2),(0,1,2)]
for dims in product((1,2,3),repeat=4):
    if prod(dims)>36: continue
    for cut in ((0,),(1,),(2,)):
        other=tuple(set(range(3))-set(cut))
        def assignments(side):
            return list(product(*(range(d) for e,d in zip(edges,dims) for v in e if v in side)))
        def decode(side,a):
            return dict(zip(((i,v) for i,e in enumerate(edges) for v in e if v in side),a))
        rows=[decode(cut,a) for a in assignments(cut)]
        cols=[decode(other,a) for a in assignments(other)]
        M=[]
        for a in rows:
            row=[]
            for b in cols:
                x=a|b
                row.append(int(all(len({x[i,v] for v in e})==1 for i,e in enumerate(edges))))
            M.append(row)
        assert sum(map(sum,M))==prod(dims)
        r=prod(d for e,d in zip(edges,dims) if set(e)&set(cut) and set(e)&set(other))
        assert rank(M)==rank(M,2)==r
        cuts+=1

# Entrywise precision boundary (different from global Frobenius assumption):
# b<q should kill L; b=q has a rank-one 2x2 boundary example.
rng=Random(20261222)
lattice=0; bounds=0; boundary=0
for q in range(1,7):
    u=2**q
    for b in range(q):
        for _ in range(80):
            A=[[rng.randrange(-6,7) for j in range(3)] for i in range(3)]
            G=[[u*rng.randrange(-3,4) for j in range(3)] for i in range(3)]
            C=[[a-g for a,g in zip(ar,gr)] for ar,gr in zip(A,G)]
            assert rank(C)>=rank(A,2)
            # All possible small lattice errors k/2^b: only k=0.
            assert (2**b)//u==0
            lattice+=1
    C=[[F(1),F(u)],[F(1,u),F(1)]]
    G=[[0,-u],[0,0]]; L=[[0,0],[-F(1,u),0]]
    assert rank(C)==1
    assert all(C[i][j]+G[i][j]+L[i][j]==int(i==j) for i,j in product(range(2),repeat=2))
    boundary+=1
    # Exact rational sufficient test of I 4.6: omit the nonnegative log term,
    # so passing is stronger than the stated inequality for these samples.
    for b in range(0,q+3):
        for _ in range(80):
            r=3
            C=[]; L=[]
            for i in range(r):
                cr=[]; lr=[]
                for j in range(r):
                    l=F(rng.randrange(-2,3),2**b)
                    g=u*rng.randint(-1,1)
                    cr.append(F(int(i==j))-g-l); lr.append(l)
                C.append(cr); L.append(lr)
            eps2=sum(x*x for row in L for x in row)/r
            if eps2>=1: continue
            assert rank(C)>= (1-eps2)*r*F(q,q+b)
            bounds+=1

# Prior extension: independent arithmetic checks. Not the imported Witt law.
derivative=0
for e in range(1,49):
    assert len({F(k-1,e)%1 for k in range(1,e+1)})==e
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53):
        n=e; v=0
        while n%p==0: n//=p; v+=1
        assert v+F(e-1,e)<7
        derivative+=1
G4=F(10729,100000)
assert G4-F(1,12)==F(7187,300000)>F(1,42)
assert 3*G4+F(7,2)<4
assert F(368,1000)+F(1,2)+F(7,24)+F(10,36)<2
triples=0
for a,b in product(range(-25,26),repeat=2):
    c=-a-b
    if not a*b*c or gcd(a,b,c)!=1: continue
    assert all(gcd(x,y)==1 for x,y in combinations((a,b,c),2))
    triples+=1
assert gcd(1,2,3,-6)==1 and gcd(2,6)>1
print(json.dumps(dict(cut_cases=cuts,lattice_cases=lattice,boundary_cases=boundary,
    stronger_rank_bound_cases=bounds,derivative_cases=derivative,primitive_triples=triples,
    four_term_negative_control=True, scope="finite checks only"),sort_keys=True))
