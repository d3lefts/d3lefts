"""Primal test. No interpolation coordinates, no floating point, no program imports.
Monomials in the n reported readings are the columns. Expand the restrictions
to each two-edit plane and to the full clean coefficient space.
"""
from itertools import combinations_with_replacement as multisets
from math import gcd
import sys

def reduce_row(basis, row, insert=True):
    row=row.copy()
    while row:
        col=min(row)
        if col not in basis:
            if insert:
                s=gcd(*row.values())
                if row[col]<0:s=-s
                basis[col]={k:v//s for k,v in row.items()}
            return row
        b=basis[col]
        x,y=b[col],row[col]
        g=gcd(x,y)
        x//=g
        y//=g
        if x!=1:
            row={k:v*x for k,v in row.items()}
        for k,v in b.items():
            z=row.get(k,0)-y*v
            if z:row[k]=z
            else:row.pop(k,None)
        if row and any(z.bit_length()>100 for z in row.values()):
            g=gcd(*row.values())
            if g>1:row={k:v//g for k,v in row.items()}
    return row

def multiply(forms):
    poly={():1}
    for row in forms:
        temp={}
        for key,value in poly.items():
            for j,c in enumerate(row):
                if c:
                    k=tuple(sorted((*key,j)))
                    temp[k]=temp.get(k,0)+value*c
        poly=temp
    return poly


from itertools import combinations
def audit(p,X,d,e=2):
    X=tuple(X)
    assert p>=3 and e>=0 and all(isinstance(x,int) for x in X)
    n=len(X)
    assert len(set(X))==n and n>=p
    cols=sorted(multisets(range(n),d),key=lambda m:len(set(m)))
    plane={}
    target={}
    M=[[x**s for s in range(p)] for x in X]
    for c,m in enumerate(cols):
        if len(set(m))<=e:
            plane['pure',c]={c:1}
            continue
        for k,v in multiply(M[i] for i in m).items():
            if v and max(k.count(j) for j in set(k))<=d-e-1:target.setdefault(k,{})[c]=v
        for s in range(p):
            for width in range(e+1):
                for faults in combinations(sorted(set(m)),width):
                    for powers,v in multiply((M[i][s],*(int(i==f) for f in faults)) for i in m).items():
                        if v and all(j+1 in powers for j in range(width)):
                            plane.setdefault((s,faults,powers),{})[c]=v
    dimension=sum(max(m.count(i) for i in m)<=d-e-1 for m in multisets(range(p),d))
    basis={}
    for w in sorted(plane.values(),key=len):reduce_row(basis,w)
    rank=len(basis)
    for w in target.values():reduce_row(basis,w)
    print(p,d,n,tuple(X),len(cols),rank,len(basis),dimension,dimension+rank-len(basis),flush=True)
    return dimension+rank-len(basis)
def complete(p,X,e):
    X=tuple(X)
    return all(audit(p,X,d,e)==0 for d in range(e+2,2*e+3))

if __name__=="__main__":
    for d in (5,6):
        for n in (6,7):
            audit(3,range(1,n+1),d)
    for n in (9,10):
        audit(4,range(1,n+1),4)
    for start in (1,0):
        audit(5,range(start,start+12),4)

    if '--full' in sys.argv:
        for start in (1,0):
            audit(6,range(start,start+14),4)
