"""Exact convex-majorant enclosure of the full-chord angular integral
(the enclosure method of Gu 2026, sec. 5; also used by Prellberg 2026).
Own implementation. Coordinates in units of 1/(96*256) of the square side;
densities as integers in units of 1/SCALE.

A table is a list of rectangles (x0,x1,y0,y1,value) with integer coordinates.
"""
from fractions import Fraction as Q
from collections import defaultdict

SIDE = 96*256

def need(ok,msg):
    if not ok: raise ValueError(msg)

def corners(rects):
    out=defaultdict(int)
    for x0,x1,y0,y1,v in rects:
        out[(x0,y0)]-=v; out[(x1,y1)]-=v; out[(x1,y0)]+=v; out[(x0,y1)]+=v
    return [(x,y,c) for (x,y),c in out.items() if c]

# the four charts: maps (x,y) -> chart coords; slopes 0<m<1 in each chart
CHARTS=[lambda x,y:(x,y), lambda x,y:(y,x), lambda x,y:(x,SIDE-y), lambda x,y:(SIDE-y,x)]

def chart_rects(rects,k):
    T=CHARTS[k]; out=[]
    for x0,x1,y0,y1,v in rects:
        a=T(x0,y0); b=T(x1,y1)
        out.append((min(a[0],b[0]),max(a[0],b[0]),min(a[1],b[1]),max(a[1],b[1]),v))
    return out

def cdiv_up(p,q):
    return -((-p)//q)

def sq_int_up(a,b,l,r):
    """Integer upper bound for integral_l^r (a+b/m)^2 dm, 0<=l<r rationals."""
    p,q=l.numerator,l.denominator; s_,t=r.numerator,r.denominator
    w=s_*q-p*t; e=s_*q+p*t
    need(w>0,'order')
    tot=cdiv_up(a*a*w,q*t)
    if b:
        need(p>0,'pole')
        tot+=cdiv_up(b*b*w,p*s_)
        cr=4*a*b   # 2ab*log(r/l) = 4ab*atanh(w/e)
        for j in range(1,12,2):
            tot+=cdiv_up(cr*w**j,j*e**j)
        if cr>0:
            tot+=cdiv_up(cr*w**13,13*e**11*(e*e-w*w))
    return tot

def chart_integral(cs,P,C):
    """Upper bound of int_0^1 g(m)^2 dm, g the convex majorant of the x-projected
    chord through vertex P; negative corners use the branch active at centre C."""
    ch=defaultdict(lambda:[0,0]); a=b=0
    for x,y,c in cs:
        X,Y=P if c>0 else C
        dx,dy=x-X,Y-y
        da,db=c*(x-P[0]),c*(P[1]-y)
        if isinstance(da,Q) and da.denominator==1: da=da.numerator
        if isinstance(db,Q) and db.denominator==1: db=db.numerator
        if dy==0:
            need(c>0,'centre on a grid line')
            if dx>0: a+=da; b+=db   # db==0
            continue
        if dy>0: a+=da; b+=db
        if dy*(dx+dy)<0:
            m=Q(-dy,dx); sg=1 if dx>0 else -1
            ch[m][0]+=sg*da; ch[m][1]+=sg*db
    need(b==0,'pole at m=0')
    l=Q(0); tot=0
    for r,(da,db) in sorted(ch.items()):
        tot+=sq_int_up(a,b,l,r); a+=da; b+=db; l=r
    return tot+sq_int_up(a,b,l,Q(1))

def box_bound(chart_corners,box):
    """box=(x0,x1,y0,y1) (rationals). Upper bound, over the closed box, of
    sum over the four charts of int_0^1 chord_x^2 dm (units coord^2*value^2).
    The majorant is convex in the point, so its maximum is at a vertex."""
    x0,x1,y0,y1=map(Q,box)
    C=((x0+x1)/2,(y0+y1)/2)
    best=0
    for P in [(x0,y0),(x0,y1),(x1,y0),(x1,y1)]:
        tot=sum(chart_integral(chart_corners[k],CHARTS[k](*P),CHARTS[k](*C)) for k in range(4))
        best=max(best,tot)
    return best
