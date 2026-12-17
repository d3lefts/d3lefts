#!/usr/bin/env python3
"""Exact horizontally and vertically swept replay of the scaled 47a witness."""
import argparse
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
import hashlib
import json
from math import isqrt
from pathlib import Path

D=2*10**14
DM=10**12
Q=D*D//DM
BASE_SHA="5014e2dd29b7ba1ab3282b1e6d82ece0aed00971dda856b7b2de817a259c3417"

def integer(s,scale):
    if not isinstance(s,str): raise ValueError("non-string rational")
    q=F(s)*scale
    if q.denominator!=1: raise ValueError(f"off grid: {s}")
    return q.numerator

def read_atoms(p):
    x=integer(p["Px"],D)
    y=integer(p["Py"],D)
    if min(x,y)<=0 or p["lam"]!="1":raise ValueError("bad period or level")
    pts=[]; seen=set()
    for ai,bi,mi in p["pts"]:
        a,b,m=integer(ai,D),integer(bi,D),integer(mi,DM)
        if not (0<=a<x and 0<=b<y and m>0 and (a,b) not in seen):
            raise ValueError("bad atom")
        seen.add((a,b)); pts.append((a,b,m))
    return x,y,pts

def boxmass(boxes,pts,X,Y):
    xmin=min(b[0] for b in boxes);xmax=max(b[1] for b in boxes)
    ymin=min(b[2] for b in boxes);ymax=max(b[3] for b in boxes)
    atoms=[]
    for a,b,m in pts:
        for i in range(-((a-xmin)//X),(xmax-a)//X+1):
            for j in range(-((b-ymin)//Y),(ymax-b)//Y+1):
                atoms.append((a+i*X,b+j*Y,m))
    atoms.sort()
    ys=sorted({b for _,b,_ in atoms})
    yi={y:i+1 for i,y in enumerate(ys)}
    t=[0]*(len(ys)+1)
    def mark(y,m):
        i=yi[y]
        while i<len(t):
            t[i]+=m
            i+=i&-i
    def total(i):
        s=0
        while i>0:
            s+=t[i]
            i-=i&-i
        return s
    events=[]; res=[0]*len(boxes)
    for k,(a,b,c,d) in enumerate(boxes):
        if a>b or c>d or any(z%200 for z in (a,b,c,d)):
            raise ValueError("invalid box")
        lo,hi=bisect_left(ys,c),bisect_right(ys,d)
        events.extend(((b,k,lo,hi,1),(a-1,k,lo,hi,-1)))
    i=0
    for x,k,lo,hi,sign in sorted(events):
        while i<len(atoms) and atoms[i][0]<=x:
            _,y,m=atoms[i]
            mark(y,m)
            i+=1
        res[k]+=sign*(total(hi)-total(lo))
    return res

def area(rects):
    ys=sorted({z for _,_,a,b in rects for z in (a,b)})
    ids={x:i for i,x in enumerate(ys)}
    events=sorted((x,ids[a],ids[b],sgn) for u,v,a,b in rects for x,sgn in ((u,1),(v,-1)))
    counts=[0]*(4*len(ys))
    covered=counts[:]
    def update(n,l,r,p,q,d):
        if p<=l and r<=q:counts[n]+=d
        else:
            mid=(l+r)//2
            if p<mid:update(2*n,l,mid,p,q,d)
            if q>mid:update(2*n+1,mid,r,p,q,d)
        if counts[n]<0:raise ValueError("negative interval cover count")
        covered[n]=ys[r]-ys[l] if counts[n] else (0 if r-l==1 else covered[2*n]+covered[2*n+1])
    old,area=0,0
    for x,p,q,d in events:
        area+=(x-old)*covered[1]; old=x
        update(1,0,len(ys)-1,p,q,d)
    if covered[1]:raise ValueError("unclosed event sweep")
    return area


OVER_SHA = "cd8afec17c35641443b74ad2e0b28356e03752436e1a2e8701b2fe305d14ff20"
S, A, B = 10**9, 10**9+2000, 10**9+2200
OLD = F(51584874061307296352886368359,30215693320480000000000000000)
CLAIM = F("1.7072217314901")
EXPECT = F("5037586744996737253399076530150488861422606015866228527032978262111/2950751300828125000000000000000000000000000000000000000000000000000")

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("base", type=Path)
    ap.add_argument("overlay", type=Path)
    cfg=ap.parse_args()
    raw=cfg.base.read_bytes()
    ov=cfg.overlay.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==BASE_SHA
    assert hashlib.sha256(ov).hexdigest()==OVER_SHA
    j=json.loads(raw)
    X,Y,pts=read_atoms(j["measure"])
    old=list(dict.fromkeys(tuple(integer(z,D) for z in w["box"]) for w in j["witnesses"]))
    new=[tuple(map(int,l.split())) for l in ov.decode().splitlines()]
    added=[tuple(map(int,l.split())) for l in Path(__file__).with_name("new_boxes.txt").read_text().splitlines()]
    boxes=old+new+added
    assert (len(pts),len(old),len(new),len(added),len(set(boxes)))==(4682,23265,4471,428,28164)
    masses=boxmass(boxes,pts,X,Y)
    M=sum(z for _,_,z in pts)
    def compute(a,b):
        rects=[];rs=[];ds=[]
        for (x,z,y,w), mass in zip(boxes,masses):
            assert mass>0
            r=isqrt((mass*Q-1)//4)
            u,v,s,t=max(0,z*a-r*S),min(X*a,x*a+r*S),max(0,w*b-r*S),min(Y*b,y*b+r*S)
            if u>=v or s>=t:
                continue
            assert 0<=u<v<=X*a and 0<=s<t<=Y*b
            slack=mass*Q-4*r*r
            assert slack>0
            rects.append((u,v,s,t));rs.append(r);ds.append(slack)
        ans=area(rects)
        assert ans==area([(s,t,u,v) for u,v,s,t in rects])
        assert 0 < ans <= X*a*Y*b
        N,h=10**16,2
        eps=F(1,10**30)
        rmax=F(max(rs),D)
        assert h*min(F(X*a,D*S),F(Y*b,D*S)) > rmax
        assert 4*(2*rmax+1)*eps < F(min(ds),D**2)
        q=F(ans,M*Q*S*S)
        return len(rects), q, q*F((N-2*h)**2,N**2)
    oldcount, old_periodic, _ = compute(S,S)
    count, periodic, rigorous = compute(A,B)
    # Our older exact radii convention may recover even more area at
    # identity, so compare the reproduced value separately from the cited baseline.
    assert old_periodic>=OLD and periodic>old_periodic
    assert (count,periodic)==(28149,F(5642097154396350237484689230847834777,3304841456927500000000000000000000000))
    assert rigorous==EXPECT and rigorous>CLAIM and rigorous>OLD
    print("old",oldcount,old_periodic)
    print("scaled",count,periodic)
    print("strict lower certificate",rigorous,">",CLAIM)
    print("PASS: exact box masses, both sweep directions, finite truncation and smearing")
if __name__=="__main__":
    main()
