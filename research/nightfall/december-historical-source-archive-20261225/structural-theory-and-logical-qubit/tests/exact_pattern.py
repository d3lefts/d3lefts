"""EFSC Corollary 6 audit, 2026-12-19.
Exact rational arithmetic; no dependencies beyond Python standard library.

Each equality of Laurent exponent slots defines a rational hyperplane.
Enumerate the intersection lattice by adjoining each possible equality.
For each flat, group slots by their equal restrictions to the flat. A
generic point of the flat avoids all other equalities, and can be scaled
to integer coordinates. Thus all realizable equality patterns occur.
Exclude flats contained in the diagonal; for each remaining flat, test
whether the coefficient-equation row space contains a grid difference.
The grid difference forces a collision for vector as well as scalar
coefficients in any characteristic-zero field.
"""
from fractions import Fraction as Q
from itertools import combinations,product
def reduce(v,B):
    v=list(v)
    for k,r in B:
        if v[k]:
            x=v[k]
            v=[a-x*b for a,b in zip(v,r)]
    return tuple(v)
def add(B,v):
    v=reduce(v,B)
    k=next((i for i,x in enumerate(v) if x),None)
    if k is None:return B
    v=tuple(x/Q(v[k]) for x in v)
    return tuple(sorted([(j,tuple(a-r[k]*b for a,b in zip(r,v))) for j,r in B]+[(k,v)]))
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
def check(L,diag,grid):
    diffs=set(diff(a,b) for a,b in combinations(L,2))
    bases={()}; frontier=[()]
    while frontier:
        B=frontier.pop()
        for d in diffs:
            C=add(B,d)
            if C not in bases:
                bases.add(C);frontier.append(C)
    total=bad=0
    for B in bases:
        if all(not any(reduce(v,B)) for v in diag):continue
        total+=1
        k=len(L)//2; groups={}
        for i,v in enumerate(L):
            coeff=groups.setdefault(reduce(v,B),[0]*k)
            coeff[i%k]+=1 if i<k else -1
        R=()
        for v in groups.values():R=add(R,tuple(v))
        if not any(not any(reduce(v,R)) for v in grid):bad+=1; print('BAD',B,R)
    print('flats',len(bases),'off-diagonal',total,'undetected',bad)
    assert bad == 0
    return len(bases), total
a,b,c,d=[tuple(int(i==j) for i in range(4)) for j in range(4)]
scale=lambda x,n:tuple(n*v for v in x)
sumv=lambda x,y:tuple(u+v for u,v in zip(x,y))
L=[a,b,scale(a,2),sumv(a,b),scale(b,2),c,d,scale(c,2),sumv(c,d),scale(d,2)]
grid=[(x,y,x*x,x*y,y*y) for x,y in product((-1,0,1),repeat=2)]
assert check(L,[diff(a,c),diff(b,d)],[diff(x,y) for x,y in combinations(grid,2)]) == (801,794)
a,c=(1,0),(0,1)
assert check([a,scale(a,2),c,scale(c,2)],[diff(a,c)],[diff(x,y) for x,y in combinations([(x,x*x) for x in (-1,0,1)],2)]) == (7,5)
print('cubic grid',[[2*x+(y-x)*(x*y-1) for y in (-1,0,1)] for x in (-1,0,1)])
