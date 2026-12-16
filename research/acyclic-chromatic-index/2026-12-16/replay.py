#!/usr/bin/env python3
"""55a: rigorous upper certificate and lower obstruction to the same tree test.
Python stdlib only. All interval endpoints are dyadics rounded outward.
"""
from collections import Counter
from fractions import Fraction
from decimal import Decimal, localcontext
from math import comb
from argparse import ArgumentParser

S = 1 << 320
N, J = 127, 128
Y = '1.23902511436919479844'
G_PASS = '1.0477660838335740'
G_FAIL = '1.0477660838335739'
W = '1.551986211873388199626'
Z = '0.614961326953079024567'
R = '0.687'

class I:
    def __init__(self, a, b=None):
        if b is not None:
            self.lo, self.hi = a, b
        else:
            if isinstance(a, I):
                self.lo, self.hi = a.lo, a.hi
                return
            f = S * Fraction(a)
            self.lo, self.hi = f.__floor__(), f.__ceil__()

    def __add__(self, other):
        other = I(other)
        return I(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-I(other))

    def __rsub__(self, other):
        return I(other) + (-self)

    def __mul__(self, other):
        other = I(other)
        p = [a*b for a in (self.lo,self.hi) for b in (other.lo,other.hi)]
        return I(min(p)//S, -(-max(p)//S))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = I(other)
        assert other.lo > 0 or other.hi < 0
        return self * I(S*S//other.hi, -(-S*S//other.lo))

    def __rtruediv__(self, other):
        return I(other)/self

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        a, b = I(1), self
        while n:
            if n&1:
                a *= b
            n >>= 1
            if n:
                b *= b
        return a

    def __abs__(self):
        if self.lo >= 0: return self
        if self.hi <= 0: return -self
        return I(0,max(-self.lo,self.hi))

    def __str__(self):
        with localcontext() as c:
            c.prec=30
            return f'[{Decimal(self.lo)/Decimal(S):.23E}, {Decimal(self.hi)/Decimal(S):.23E}]'

def exp(x):
    x=I(x)
    assert 0 <= x.lo <= x.hi <= 3*S
    total=term=I(1)
    for k in range(1,111):
        term=term*x/k
        total+=term
    # After the first omitted term, all successive ratios <= 3/112 < 1/2.
    rem=2*term*x/111
    return total+I(0,rem.hi)

def coshsinh(x):
    p=exp(x); m=1/p
    return (p+m)/2,(p-m)/2

def conv_into(dest, a, b):
    for i, ai in a.items():
        for j, bj in b.items():
            dest[i+j] += ai*bj

def counts():
    # M=exp(sum_j T(z^j,w^j)/j).  n M_n=sum_k D_k M_{n-k}
    # for D=z*d(log M)/dz. Child tree sizes are odd, so the parity
    # of multiset size in z equals the parity of the number of children.
    t=[{} for _ in range(N+1)]
    m=[{0:1}]; d=[{}]; t[1]={0:1}
    for n in range(1,N):
        dn=Counter()
        for a in range(1,n+1,2):
            if n%a==0:
                for i,c in t[a].items(): dn[i*(n//a)]+=a*c
        d.append(dn)
        mn=Counter()
        for k in range(1,n+1): conv_into(mn,d[k],m[n-k])
        assert all(c%n==0 for c in mn.values())
        m.append({i:c//n for i,c in mn.items()})
        if n>=4 and n%2==0:
            pairs=Counter()
            for a in range(1,n,2): conv_into(pairs,t[a],t[n-a])
            for i,c in t[n//2].items(): pairs[2*i]+=c
            assert all(c%2==0 for c in pairs.values())
            tt={i+1:c-pairs[i]//2 for i,c in m[n].items()}
            assert all(c>=0 for c in tt.values())
            t[n+1]={i:c for i,c in tt.items() if c}
        assert all(i*4<=n for i in t[n+1])
    return t

def tiny_direct(t, lim=17):
    # independently enumerate canonical trees of small size
    by_size={1:[()]}
    internals={():0}
    for n in range(3,lim+1,2):
        pool=[(s,b) for s,bs in by_size.items() for b in bs]
        def visit(rem, start, kids):
            if not rem:
                if len(kids)>=4 and len(kids)%2==0:
                    yield tuple(kids)
                return
            for k in range(start,len(pool)):
                s,b=pool[k]
                if s>rem: break
                yield from visit(rem-s,k,kids+[b])
        by_size[n]=list(visit(n-1,0,[]))
        for b in by_size[n]: internals[b]=1+sum(internals[c] for c in b)
        assert Counter(internals[b] for b in by_size[n]) == t[n]
    print('Direct canonical-tree cross-check through n=17: PASS')

def sums(t,z,w,y=None):
    r=I(R)
    a=b=I(0); p2=None; zj=z; wj=w
    for j in range(2,J+1):
        zj*=z; wj*=w
        ps=[wj**i for i in range(N//4+1)]
        v=I(0)
        for n in range(N,0,-1):
            v=zj*(v+sum(c*ps[i] for i,c in t[n].items()))
        if y is not None:
            v+=y*r**((j-1)*(N+1))
        if j==2: p2=v
        if j%2==0: a+=v/j
        else: b+=v/j
    if y is not None:
        # Upper-bound both parity sums separately; adding the full tail
        # bound to each is valid. Do not modify p2 in the subtraction.
        tail=p2*r**(J-1)/((J+1)*(1-r))
        a+=tail; b+=tail
    return a,b,p2

def res(z,w,y,parts):
    a,b,p2=parts
    ch,sh=coshsinh(y+b)
    e=exp(a)
    return z*(1+w*(e*ch-1-(y*y+p2)/2))-y, z*w*(e*sh-y)-1

def params(s):
    g=I(s)
    q=1-1/exp(1/g)
    return q,1/(g*q)

def main():
    p=ArgumentParser()
    p.add_argument('--negative', action='store_true',help='try to certify the stronger, impossible tree threshold')
    args=p.parse_args()
    if not __debug__: raise ValueError('run without -O')
    t=counts(); tiny_direct(t)
    q,a=params(G_PASS)
    y,z,w,r=map(I,(Y,Z,W,R))
    assert (z-q).lo>0 and (w-a).lo>0 and w.lo>S
    assert (r**4-z**4*w).lo>0 and r.hi<S
    print('strict z-q:',z-q,'strict w-a:',w-a)
    margin=-res(z,w,y,sums(t,z,w,y))[0]
    print('supersolution margin:',margin)
    assert margin.lo>0
    print('Upper bound on C_55a =',Fraction(G_PASS)+2)
    q,a=params(G_FAIL)
    lower=sums(t,q,a)
    delta=I('1e-9')
    l=res(q,a,y-delta,lower)[1]
    u=res(q,a,y+delta,lower)[1]
    v,d=res(q,a,y,lower)
    # F''>=0 for y>=0. Minimizer in [y-delta,y+delta],
    # and the tangent at y bounds the minimum on this bracket.
    assert l.hi<0<u.lo
    m=v-delta*abs(d)
    print('positive lower bound on the minimum truncated residual:',m)
    assert m.lo>0
    print('Cutoff for weighted unordered-tree method is above',Fraction(G_FAIL)+2)
    if args.negative:
        raise SystemExit('REJECTED: the requested stronger tree test is impossible')
    print('PASS')

if __name__=='__main__': main()
