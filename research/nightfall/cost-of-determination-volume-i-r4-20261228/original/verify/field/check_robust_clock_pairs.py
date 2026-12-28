#!/usr/bin/env python3
"""Exact finite-field rank witness: full rank mod p implies full rank over Q.
Each line-incidence type of the moment-curve planes is covered; proof for arbitrary
real nodes/lines in the companion note. No floating point."""
from itertools import combinations
from fractions import Fraction
from math import prod, lcm
P = 1000003

def rank(rows, n):
    a=[[x%P for x in row] for row in rows]
    r=0
    for col in range(n):
        pivot=next((i for i in range(r,len(a)) if a[i][col]),None)
        if pivot is None: continue
        a[r],a[pivot]=a[pivot],a[r]
        z=pow(a[r][col],-1,P)
        for j in range(col,n): a[r][j]=a[r][j]*z%P
        for i in range(r+1,len(a)):
            z=a[i][col]
            if z:
                for j in range(col,n): a[i][j]=(a[i][j]-z*a[r][j])%P
        r+=1
        if r==n: return r
    return r

def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b): return sum(x*y for x,y in zip(a,b))

def design(d,e):
    assert d%2==0 and d>=4
    h=e+1; k=d//2+h; nodes=list(range(k))
    wq=[Fraction(1,prod(t-u for u in nodes if u!=t)) for t in nodes]
    scale=lcm(*(w.denominator for w in wq)); w=[int(scale*x) for x in wq]
    rows=[]
    for l in range(h):
        a=[0]*(2*k); b=[0]*(2*k)
        for i,t in enumerate(nodes):
            v=w[i]*t**l; a[2*i]=v; b[2*i]=t*v; b[2*i+1]=-v
        rows.extend([a,b])
    assert rank(rows,2*k)==2*h
    # Every gradient component respects all relations, over the integers.
    grads=[v for t in nodes for v in [(-t,1,0),(-t*t,0,1)]]
    assert all(sum(row[j]*grads[j][c] for j in range(2*k))==0 for row in rows for c in range(3))
    normals=[(1,t,t*t) for t in nodes]
    lines={(1,0,0),None}
    for i,t in enumerate(nodes):
        # Only one incidence: linear polynomial T−t.
        lines.add((-t,1,0))
    for s,t in combinations(nodes,2):
        # Two incidences: the polynomial (T−s)(T−t).
        lines.add((s*t,-s-t,1))
    for ell in lines:
        if ell is not None: assert 0<=sum(dot(ell,n)==0 for n in normals)<=2
    total=0
    for erased in combinations(range(k),e):
        for ell in lines:
            a=rows.copy()
            for i,t in enumerate(nodes):
                if i in erased: continue
                x=(t*t,0,-1); y=(-t,1,0)
                if ell is not None: x=cross(ell,x); y=cross(ell,y)
                for X,Y in zip(x,y):
                    row=[0]*(2*k); row[2*i]=X; row[2*i+1]=Y; a.append(row)
            assert rank(a,2*k)==2*k,(d,e,erased,ell)
            total+=1
    print(f"PASS d={d}, e={e}, k={k}: {total} full-rank exact witnesses")
    return total

if __name__=='__main__':
    total=sum(design(d,e) for d,e in [(4,0),(4,1),(4,2),(4,3),(6,1),(8,2),(20,1)])
    print(f"PASS {total} total witnesses")
