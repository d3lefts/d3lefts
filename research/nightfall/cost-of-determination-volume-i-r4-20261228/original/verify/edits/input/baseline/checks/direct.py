"""Primal test. No interpolation coordinates, no floating point, no program imports.
Monomials in the n reported readings are the columns. Expand the restrictions
to each single-edit plane and to the full clean coefficient space.
"""
from itertools import combinations_with_replacement as multisets
from math import comb, gcd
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

def spaces(p,nodes,d):
    n=len(nodes)
    assert p>=3 and len(set(nodes))==n and n>=p and d>=3
    matrix=[[x**s for s in range(p)]for x in nodes]
    cols=sorted(multisets(range(n),d),key=lambda m:len(set(m)))
    clean={}
    plane={}
    for index,m in enumerate(cols):
        for key,w in multiply(matrix[i] for i in m).items():
            if w:clean.setdefault(key,{})[index]=w
        for s in range(p):
            # Expand the d factors (axis scale * x_i^s + fault * [i=j]).
            for j in set(m):
                for key,v in multiply((matrix[i][s],int(i==j)) for i in m).items():
                    if v:
                        plane.setdefault((s if 0 in key else -1,j if 1 in key else -1,key.count(1)),{})[index]=v
            # The constant-in-fault term above is identical for all edited coordinates.
    basis={}
    for w in sorted(plane.values(),key=len):reduce_row(basis,w)
    return basis,clean,len(cols)

def data(p,X,d):
    A,R,N=spaces(p,X,d)
    expected=comb(p+d-1,d)-p*p
    C=A.copy()
    for r in R.values():reduce_row(C,r)
    return len(A),len(C),expected-(len(C)-len(A))
def grid():
    cases=[
    (3,(-3,0,1)), (3,(-3,0,1,2)), (3,(1,2,3,4)),
    (3,(0,1,2,3,4)), (3,(-7,-2,0,1,11)),(3,(1,2,3,4,5)),(3,(-5,-3,1,3,5)),
    (3,(-3,-2,-1,1,2,3)),(3,(0,1,2,3,4,5)),
    (4,(-3,-2,0,1,2,3)), (4,(0,1,2,3,4,5)), (4,(1,2,3,4,5,6)),
    (4,(-3,-2,-1,0,1,2,3)), (5,(-3,-2,-1,0,1,2,3)),
    (5,(-4,-3,-2,-1,1,2,3,4)), (5,(1,2,3,4,5,6,8,11)),
    (6,tuple(range(-4,5))), (6,tuple(range(-4,4))+(5,)), (6,tuple(range(1,10))),
    (6,tuple(range(-4,6))), (7,(-5,-4,-3,-2,-1,1,2,3,4,5)),
    (7,tuple(range(-5,5))), (7,tuple(range(-6,4))),
    (8,tuple(range(-5,6))),(8,tuple(range(-5,5))+(8,)),(8,tuple(range(-5,4))+(7,8)),
    (8,tuple(range(-6,6))), (9,tuple(range(-6,6))),
    (10,tuple(range(-6,7))), (10,tuple(range(-7,7)))]
    print('p  nodes  degree  plane rank  stacked rank  missing dimensions')
    ntest=0
    for p,X in cases:
        n=len(X)
        for d in ([3,4] if p<=4 and n<8 or p==5 and n==7 else [3]):
            a,b,gap=data(p,X,d)
            print(p,','.join(map(str,X)),d,a,b,gap,flush=True)
            if n>=p+2 and d==4:assert gap==0
            if d==3:
                if n<=p+1:assert gap>0
                elif n==p+2:assert (gap==0)==(p==3 and 0 in X)
                elif n==p+3:assert gap==max(0,p-1-len({abs(x)for x in X if x}))
                else:assert gap==0
            ntest+=1
    print('PASS direct integer matrices',ntest)
if __name__=='__main__':
    if not __debug__:sys.exit('assertions required')
    grid()
