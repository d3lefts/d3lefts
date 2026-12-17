#!/usr/bin/env python3
"""Exact Brun lower bound with a hybrid wheel and optimal block-mean clamping."""
import sys,json,lzma
from math import prod
from pathlib import Path
PRIMES=(5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71)
P=prod(p-2 for p in PRIMES)
Q=6*prod(PRIMES)
K=10**25
A=(10**17,10**18)
M=[8845932851606583870445087810664,787856580445094973890123224025552,70616429955273062262709840557248156]
S=[M[i+1]-M[i] for i in (0,1)]
counts={10**16:10304195697298,2*10**16:19831847025792,10**17:90948839353159,10**18:808675888577436,4*10**18:3023463123235320,10**19:7237518093734545}
base=1834700669441*(K//10**12)
original=18418016966563875508813856
# Integer ceiling of the six-exact / twelve-inclusion discrepancy certificate.
E=16007926
def rows(path):
    op=lzma.open if path.endswith('.xz') else open
    stop=total=0
    with op(path,'rb') as f:
        for line in f:
            tag,word,x,h,n=line.split()
            assert (tag,word)==(b'twin_A007508:',b'block')
            a,h,n=int(x),int(h),int(n)
            assert a==stop and a%2==h%2==0 and h>0 and n>=0
            b=a+h;stop=b;total+=n
            if b in counts: assert total==counts[b]
            if a>=A[0]:
                j=int(a>=A[1]);assert A[j]<=a<b<=10*A[j]
                yield j,a,b,n
            else: assert b<=A[0]
    assert stop==10**19

def calc(path,E):
    lo=[0,0];hi=[0,0];nr=[0,0]
    for j,a,b,n in rows(path):
        W=Q*max(n-E,0)**2
        L=2*n*P*a+W;U=2*n*P*b-W
        assert L<=U
        lo[j]+=L;hi[j]+=U;nr[j]+=1
    goal=[s*P for s in S]
    assert all(a<=t<=b for a,t,b in zip(lo,goal,hi))
    assert nr==[360003,3600004]
    T=[0,0]
    for j,a,b,n in rows(path):
        if T[j] or n==0:continue
        W=Q*max(n-E,0)**2
        p=2*n*P;L=p*a+W;U=p*b-W
        if lo[j]+U-L<goal[j]:
            lo[j]+=U-L
        else:
            t=goal[j]-lo[j]+L
            assert L<=t<=U
            T[j]=(t+p//2)//p
    print('T',T,flush=True);assert all(A[i]<=T[i]<=10*A[i] for i in (0,1))
    sumt=[-K*s//(t*t) for s,t in zip(S,T)]
    tangent=[-K*s//(t*t) for s,t in zip(S,T)]
    fixed=[-K*s//((11*a//2)**2) for s,a in zip(S,A)]
    variance=[0,0]
    for j,a,b,n in rows(path):
        if n==0:continue
        N=max(n-E,0);W=Q*N*N; p=2*n*P;t=T[j];t2=t*t
        u=min(p*b-W,max(p*a+W,p*t))
        sumt[j]+=2*K*n*(p*p*t2+u*u)//(p*u*t2)
        r=min(b,max(a,t));r2=r*r
        tangent[j]+=K*(2*n*P*r*(t2+r2)+W*abs(t2-r2))//(P*r2*t2)
        r=min(b,max(a,11*A[j]//2));q=(11*A[j]//2)**2
        fixed[j]+=K*(2*n*P*r*(q+r*r)+W*abs(q-r*r))//(P*r*r*q)
        variance[j]+=K*N**3*Q**2//(6*P**2*b**3)
    J=[a+b for a,b in zip(sumt,variance)]
    return dict(E=E,T=T,rows=nr,joint=J,prefix=base,scaled_result=base+sum(J),
                without_variance=sumt,variance=variance,endpoint_with_opt_T=tangent,endpoint_with_old_T=fixed)

if __name__=='__main__':
    answer=calc(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else E)
    print(json.dumps(answer,indent=2))
    z=answer['scaled_result'];delta=z-original
    assert delta>0
    print('bound',f'{z//K}.{z%K:025d}')
    print('gain scaled',delta)
    if len(sys.argv)>3:Path(sys.argv[3]).write_text(json.dumps(answer,indent=2)+'\n')
