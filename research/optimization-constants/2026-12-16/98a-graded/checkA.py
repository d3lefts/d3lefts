#!/usr/bin/env python3
"""Checker A for the 98a multi-height final patch. Exact rational arithmetic.
Usage: python3 -I checkA.py TABLE PATCH [workers]
TABLE = Kawane's v96_c98a_record.dat (pinned), PATCH = patch.json."""
import sys, os, json
from hashlib import sha256
from fractions import Fraction as Q
from concurrent.futures import ProcessPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enclose import corners, chart_rects, box_bound, need, SIDE
from loads import load, directions, tvals
N,D=96,256
LAM=Q(100000073,10**8)
SC=10**13                          # density unit: 1e-13
PI0=Q(314159265,10**8)             # pi0 < pi
LIM=1-Q(1,10**8)
EXT=[(2560,8422049967282687),(5120,16844099800291015),(10240,33688198666096682),
     (16384,53901104058291237),(16384,53901094566748863),(16384,53881984410588252),
     (2560,8422049506752382),(5120,16844099228711172),(10240,33688197573709737),
     (16384,53900938126127996),(16384,53872652149808660)]   # inherited angular maxima (inputs)
def load_inputs(table,patch):
    data=open(table,'rb').read()
    need(sha256(data).hexdigest()=='f1a6d53554df77e30b2fc91056174dcd0058b105259b0fb18fa77b19f2109a8c','table hash')
    d=list(map(int,data.split())); need(d[0]==N and len(d)==1+N*N+(N+1)**2,'size')
    h=[d[1+i*N:1+(i+1)*N] for i in range(N)]
    need(h==[list(r) for r in zip(*h)] and min(map(min,h))>=0,'table')
    need(sum(map(sum,h))==1445165795 and h[90][90]==6065,'mass')
    P=json.load(open(patch,'rb'))
    return h,P
def init(h,P):
    global BASE,PATCH,G,S0
    G=P['G']; S0=P['box']; need(D%G==0 and (D//G)%S0==0,'grid')
    BASE=[(D*i,D*(i+1),D*j,D*(j+1),h[i][j]*100000073) for i in range(N) for j in range(N) if h[i][j]]
    PATCH=[(int(a),int(b),int(e)) for a,b,e in P['patch']]
def sub(a,b):
    s=D//G
    return (90*D+s*a,90*D+s*(a+1),90*D+s*b,90*D+s*(b+1))
def risk(cc,box):
    return Q(3*box_bound(cc,box),(SIDE*SC)**2)/PI0**2
def check(k):
    rects=BASE+[sub(a,b)+(e*10**8,) for a,b,e in PATCH[:k+1]]
    cc=[corners(chart_rects(rects,c)) for c in range(4)]
    x0,x1,y0,y1=sub(*PATCH[k][:2])
    todo=[(X,X+S0,Y,Y+S0) for X in range(x0,x1,S0) for Y in range(y0,y1,S0)]
    worst=Q(0); nbox=0
    while todo:
        bx=todo.pop(); r=risk(cc,bx); nbox+=1
        if r<LIM: worst=max(worst,r); continue
        X0,X1,Y0,Y1=bx; hs=Q(X1-X0)/2
        need(hs>=Q(1,2),'subcell %d: box %s bound %.10f not below 1-1e-8'%(k,bx,float(r)))
        todo+=[(X0+i*hs,X0+(i+1)*hs,Y0+j*hs,Y0+(j+1)*hs) for i in (0,1) for j in (0,1)]
    return k,worst,nbox
def main():
    h,P=load_inputs(sys.argv[1],sys.argv[2]); init(h,P)
    need(len(set((a,b) for a,b,_ in PATCH))==len(PATCH),'repeated subcell')
    need(all(0<=a<G and 0<=b<G and e>0 for a,b,e in PATCH),'entries')
    # 1. sites outside the patch: earlier mass only decreases; inherited angular maxima
    k=max(Q(v,b*10**12) for b,v in EXT)
    need(3*LAM**2*k<LIM*PI0**2,'exterior coefficient')
    print('Exterior: inherited angular maximum',k,'scaled coefficient < 1-1e-8')
    # 2. line loads, primitive heights 1..4 exactly; >=5 by max height/5
    emax=Q(max(e for _,_,e in PATCH),10**5)
    glob=max(max(load(h,a,b,t) for t in tvals(a,b)) for a,b in directions())
    near=max(max(load(h,a,b,t) for t in tvals(a,b,(90,91,90,91))) for a,b in directions())
    tail=max(LAM*Q(max(map(max,h)),10**5),LAM*Q(h[90][90],10**5)+emax)/5
    A=max(LAM*glob, LAM*near+emax/N, tail)
    need(A<2,'line loads')
    print('Line loads: tail',float(tail),' base max',glob,' through cell (90,90)',near,' excess max',emax,' bound A =',float(A))
    # 3. patch sites
    W=int(sys.argv[3]) if len(sys.argv)>3 else 1
    worst=Q(0); boxes=0
    with ProcessPoolExecutor(W,initializer=init,initargs=(h,P)) as ex:
        idx=[int(os.environ['ONLY'])] if os.environ.get('ONLY') else range(len(PATCH))
        for k,r,nb in ex.map(check,idx):
            a,b,e=PATCH[k]; boxes+=nb; worst=max(worst,r)
            print('%3d  subcell (%2d,%2d)  excess %6d/1e5  boxes %3d  bound %.10f  PASS'%(k,a,b,e,nb,float(r)),flush=True)
    if os.environ.get('ONLY'): print('PARTIAL RUN (one subcell): no claim'); return
    print('Patch: %d subcells, %d boxes, worst bound %.10f < 1-1e-8'%(len(PATCH),boxes,float(worst)))
    mass=LAM*Q(sum(map(sum,h)),N*N*10**5)+Q(sum(e for _,_,e in PATCH),10**5*(N*G)**2)
    pre=Q(1849819204062653201,1179648000000000000)
    print('MASS',mass,'=',float(mass))
    print('gain over 1849819204062653201/1179648000000000000 [Pre2026c]:',mass-pre,'=',float(mass-pre))
    return mass
if __name__=='__main__': main()
