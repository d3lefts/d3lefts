"""Rank tests of the projected first-order measurement model. Exact integers only."""
from itertools import product, combinations
from math import gcd

def cross(a,b):
    return [a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3)]

def pair(t):
    # Columns are response to the four coefficients (x,y,z,value).
    # Jet pair Y-tX, Z-t*t*X+t with unit coordinates at the origin.
    u,v=(-t,1,0,0),(-t*t,0,1,t)
    return [[v[j]*u[i]-u[j]*v[i] for i in range(3)] for j in range(4)]

def rank(ts,line):
    mat=[]
    for t in ts:
        cols=pair(t)
        if any(line): cols=[cross(line,col) for col in cols]
        mat.extend(map(list,zip(*cols)))
    piv=0
    for i in range(4):
        r=next((s for s in range(piv,len(mat)) if mat[s][i]),None)
        if r is None: continue
        mat[r],mat[piv]=mat[piv],mat[r]
        a=mat[piv]
        for s in range(piv+1,len(mat)):
            b=mat[s]
            if b[i]: mat[s]=[a[i]*u-b[i]*v for u,v in zip(b,a)]
        piv+=1
    return piv

def lines():
    yield (0,0,0)
    for j in product(range(-4,5),repeat=3):
        if gcd(*j)==1 and next(i for i in j if i)>0:
            yield j

if __name__=="__main__":
    nodes=range(-3,4)
    checks=0
    for ts in combinations(nodes,3):
        vecs=set(lines())
        vecs.update((a*b,-a-b,1) for a,b in combinations(ts,2))
        for line in vecs:
            if rank(ts,line)!=4:raise ArithmeticError((ts,line))
            checks+=1
    print("Three-pair full rank:",checks,"node-triple and line checks")
    for a,b in combinations(nodes,2):
        line=(-a,1,0)
        if rank([a,b],line)>=4:raise ArithmeticError((a,b))
    print("Two fixed pairs lose rank on the constructed line for all 21 tested pairs")

