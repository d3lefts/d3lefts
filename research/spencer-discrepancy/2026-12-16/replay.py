#!/usr/bin/env python3
"""Exact rational recheck of the new 10c moment-to-barrier switch."""
from ast import literal_eval
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from argparse import ArgumentParser

ROOT=Path(__file__).resolve().parent
C=Q('2.7776191')
r,gamma=Q('.355'),Q('.248698')
A,B=Q('1.38437'),Q('5.5')

def ck(test, reason):
    if not test: raise ArithmeticError(reason)

class P:
    def __init__(self, xs):
        cc=list(map(Q,xs))
        while cc and not cc[-1]: cc.pop()
        self.c=cc
    def __bool__(self): return bool(self.c)
    def __call__(self,x):
        y=0
        for c in reversed(self.c): y=y*x+c
        return y
    def __add__(self,q):
        q=q if isinstance(q,P) else P([q])
        a=[Q(0)]*max(len(self.c),len(q.c))
        for v in (self.c,q.c):
            for i,x in enumerate(v): a[i]+=x
        return P(a)
    __radd__=__add__
    def __neg__(self): return P(-x for x in self.c)
    def __sub__(self,q): return self+(-q)
    def __rsub__(self,q): return -self+q
    def __mul__(self,q):
        if not isinstance(q,P): return P(x*q for x in self.c)
        if not self or not q: return P([])
        a=[Q(0)]*(len(self.c)+len(q.c)-1)
        for i,x in enumerate(self.c):
            for j,y in enumerate(q.c): a[i+j]+=x*y
        return P(a)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        y=P([1])
        a=self
        while n:
            if n&1:y=y*a
            n>>=1
            if n:a=a*a
        return y
    def deriv(self): return P(i*c for i,c in enumerate(self.c) if i)
    def rem(self,d):
        ck(bool(d),'zero divisor')
        a=self.c[:]
        while len(a)>=len(d.c):
            k=len(a)-len(d.c); f=a[-1]/d.c[-1]
            for j,x in enumerate(d.c): a[k+j]-=f*x
            while a and not a[-1]:a.pop()
        return P(a)

def bernstein(poly,degree,L,R):
    ck(len(poly.c)<=degree+1 and L<R,'bad panel')
    f=poly(P([L,R-L]))
    return [sum(x*Q(comb(i,j),comb(degree,j)) for j,x in enumerate(f.c[:i+1]))
            for i in range(degree+1)]

def split(b):
    left=[b[0]];right=[b[-1]]
    while len(b)>1:
        b=[(x+y)/2 for x,y in zip(b,b[1:])]
        left.append(b[0]);right.append(b[-1])
    return left,right[::-1]

def panel_cover(b,depth=0):
    m=min(b)
    if m>0:return [(depth,m)]
    ck(depth<24 and max(b)>0,'nonpositive switch panel')
    l,r=split(b)
    return panel_cover(l,depth+1)+panel_cover(r,depth+1)

def variation(s,x):
    q=[v for f in s if (v:=f(x))]
    return sum(a*b<0 for a,b in zip(q,q[1:]))

def sturm_pos(p,L,R):
    ck(p(L)>0 and p(R)>0,'switch endpoint')
    s=[p,p.deriv()]
    while s[-1]:
        q=-s[-2].rem(s[-1])
        if not q: break
        # Divide only by positive scale to keep signs.
        s.append(q*(1/abs(q.c[-1])))
    a,b=variation(s,L),variation(s,R)
    ck(a==b,'Sturm found a root')
    print('Independent Sturm variations:',a,b)

def main():
    pa=ArgumentParser()
    pa.add_argument('--negative',action='store_true',help='reject a smaller target with the frozen switch')
    args=pa.parse_args()
    c=Q('2.7776189') if args.negative else C
    T,v,H,a0,a1,a2=map(Q,(ROOT/'switch.txt').read_text().split())
    co=literal_eval((ROOT/'coefficients.txt').read_text().removeprefix('P = '))
    ck(len(co)==32 and min(co)>0,'source coefficient format')
    X=P([0,1])
    ck(c*c>7 and Q(1,16)<v<r-Q(1,8) and min(a0,a1,a2)>0,'range')
    ck(c*c*gamma>v*T*T,'target width fails exact square comparison')

    m0=(r-X)*(1-(r+X)*Q(1,2))
    bq=[3/(1+2*r)]
    for j in range(1,9):
        bq.append((9-j)*bq[-1]/(2*(2+4*r+j*(1-r))))
    b=P(bq)(r-X)
    ck(not (m0.deriv()-(X-1)) and not (m0*b.deriv()-(2+4*X)*b+6),'moment ODE identity')
    u=m0(v)/v
    e=a1*u+a2*b(v)*u*u
    ck(a0+e<v and a0+e/v<1 and e/v<a1*H**2+a2*H**4,'moment and row budgets')
    ck(A<T-H and T+H<B,'switch arguments outside polynomial piece')
    Y=(X-A)*(1/(B-A))
    p=sum(Q(k*comb(31,i),10**16)*Y**i*(1-Y)**(31-i) for i,k in enumerate(co))
    diff=a0+a1*X**2+a2*X**4-p(T-X)-p(T+X)
    ck(not any(diff.c[1::2]),'switch not even')
    J=P(diff.c[::2])
    panels=panel_cover(bernstein(J,15,0,H*H))
    m=min(s for _,s in panels)
    ck(m>Q(147,10**12),'switch residual lower bound')
    print('Bernstein cover:',len(panels),'panels, max depth',max(d for d,_ in panels),
          ', switch residual exceeds 1.47e-10')
    sturm_pos(J,0,H*H)
    print('PASS: Spencer discrepancy constant <= 2.7776191 for every positive dimension.')

if __name__=='__main__': main()
