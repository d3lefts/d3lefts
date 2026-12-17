"""Exact line loads of a 96x96 piecewise-constant table (cell units).
Line family for primitive (a,b): {(x,y): -b*x + a*y = t}. Load = (1/max(|a|,|b|)) * integral of
rho against the dominant coordinate, divided by 96 (normalised side) and 10^5 (height unit)."""
from fractions import Fraction as Q
from math import gcd, floor
N=96
def load(h,a,b,t):
    if abs(a)<abs(b):
        return load([list(r) for r in zip(*h)],b,a,-t)   # swap x<->y
    # |a|>=|b|, a!=0: y=(t+b x)/a
    tot=Q(0)
    for i in range(N):
        ya=Q(t+b*i,a); yb=Q(t+b*(i+1),a)
        lo,hi=min(ya,yb),max(ya,yb)
        for j in range(max(0,floor(lo)),min(N,floor(hi)+1)):
            if not h[i][j]: continue
            if b==0:
                L=Q(1) if j<lo<j+1 else Q(0)
                if lo==j or lo==j+1: raise ValueError('axis line on grid edge')
            else:
                # x where y=j and y=j+1
                x1=Q(a*j-t,b); x2=Q(a*(j+1)-t,b)
                L=max(Q(0),min(Q(i+1),max(x1,x2))-max(Q(i),min(x1,x2)))
            tot+=h[i][j]*L
    return tot/max(abs(a),abs(b))/N/10**5
def directions(H=4):
    return [(a,b) for a in range(-H,H+1) for b in range(0,H+1)
            if (a,b)!=(0,0) and gcd(abs(a),b)==1 and max(abs(a),b)<=H and (b>0 or a>0)]
def tvals(a,b,box=None):
    """Breakpoint intercepts covering all lines (or those meeting box=(i0,i1,j0,j1))."""
    if box is None: box=(0,N,0,N)
    i0,i1,j0,j1=box
    ts=[-b*x+a*y for x in (i0,i1) for y in (j0,j1)]
    lo,hi=min(ts),max(ts)
    if a==0 or b==0:   # axis: constant on open unit intervals
        return [Q(2*k+1,2) for k in range(lo,hi)]
    return list(range(lo,hi+1))
