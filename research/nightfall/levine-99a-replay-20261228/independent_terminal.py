"""Independent literal check of each supplied terminal numeric certificate.
All candidate ordered pairs over original and two fresh coordinates tested.
No conclusion about assembly coverage is made here."""
from itertools import product,permutations
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
import numpy as np,json
D=Path('bundle/src/rank4')
def parity(a):return a.bit_count()%2
def sign(a,r):return 1-2*parity(a&r)
def edges(s):return [(ord(a)-97,ord(b)-97) for a,b in zip(s[::2],s[1::2])]
@lru_cache(None)
def colors(m):return np.array(list(product((-1,1),repeat=m)),dtype=np.int64)
def term(s,u,j,h,w,E,pair=None):
    assert s[:14]==u[:14]
    T=edges(s);V=edges(u)
    m=len(set(s+u))
    if pair is not None:
        assert pair[0]!=pair[1] and 0<=min(pair) and max(pair)<m+2
        m=max(m,max(pair)+1)
    assert len(w)==31+(pair is not None) and min(w)>=0
    assert w[0]+w[15]+sum(w[30:])>0
    B=[[0]*m for _ in range(32)];cst=0
    def add_freq(a,p,scale,phi=None):
        i,k=p
        assert 0<=i<m and 0<=k<m
        for r,row in enumerate(B):
            val=scale*sign(a,r if phi is None else phi[r]);row[i]+=val;row[k]-=val
    def side(edges_,weights,b):
        nonlocal cst
        a=weights[0];cst-=32*a
        # J and hyperplane differences, calculated from kernels.
        for f,p in enumerate(edges_,1):
            g=f if f<8 else f-8+b
            k=(a if f>=8 else 0)
            for d,z in zip((i for i in range(1,16) if i!=8),weights[1:]):
                k+=z*((f<8)-(parity(f&d)==0))
            add_freq(g,p,5*k)
    side(T,w[:15],8);side(V,w[15:30],16)
    known=list(zip(range(1,24),T+V[7:]))
    if pair is not None:known.append((24+j,pair))
    for z,data in E:
        assert z>=0
        if data[0]==-1:
            _,i,p,q=data
            assert pair is not None and 0<=i<len(known)
            f,edge=known[i];add_freq(f,edge,5*z);add_freq(f,(p,q),-5*z)
        else:
            phi,p,q,k=data
            assert 1<=k<=3 and len(phi)==32 and all(0<=r<1<<k for r in phi)
            assert len(p)==len(q)==(1<<k)-1
            for f,edge in enumerate(T[:7],1):add_freq(f,edge,5*z)
            for f,edge in enumerate(zip(p,q),1):add_freq(f,edge,-5*z,phi)
            cst-=4*z*(8-(1<<k))
    a=sum(w[30:]);cst-=128*a
    for f,edge in known[:23]:add_freq(f,edge,5*a*(2 if f<8 else 1))
    if pair is None:
        add_freq(h,T[h-1],-10*a)
        freq=[24+j,24+(j^h)];amp=20*a
    else:
        add_freq(24+j,pair,10*a);add_freq(h,T[h-1],-10*w[-1])
        freq=[24+(j^h)];amp=10*w[-1]
    lim=max(sum(abs(x) for x in row) for row in B)+abs(cst)+2*amp
    assert lim*(1<<(m+2))<2**63
    # Evaluate the full cube including two independent new coordinates.
    Y=colors(m+2);base=Y[:,:m]@np.array(B,dtype=np.int64).T+cst
    maxima=[]
    for f in freq:
        plus=base[:,[sign(f,r)==1 for r in range(32)]].max(1)
        minus=base[:,[sign(f,r)==-1 for r in range(32)]].max(1)
        best=None
        for p,q in permutations(range(m+2),2):
            delta=amp*(Y[:,p]-Y[:,q])
            total=int(np.maximum(plus+delta,minus-delta).sum())
            if best is None or total>best:best=total
        maxima.append(Fraction(best,len(Y)))
    value=sum(maxima)
    assert value<=0,(s,u,j,h,pair,value)
    return value
fixed=[];free=[]
for s,t,u,j,records in json.loads((D/'final.json').read_text()):
    for p,q,w,E in records:fixed.append(term(s,u,j,1,w,E,(p,q)))
for s,u,j,h,*extra in json.loads((D/'supp.json').read_text()):
    if h:
        free.append(term(s,u,j,h,*extra))
    else:
        for p,q,w,E,h in extra[0]:fixed.append(term(s,u,j,h,w,E,(p,q)))
assert len(fixed)==222 and len(free)==144
assert max(fixed)==Fraction(-456125,32)
assert max(free)==Fraction(-82921,64)
print('fixed certificates',len(fixed),'maximum',max(fixed))
print('free certificates',len(free),'maximum two-mean sum',max(free),'actual midpoint maximum',max(free)/2)
print('PASS')
