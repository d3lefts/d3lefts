# Extracted verbatim from research/nightfall/2026-12-09-branch-magic/manuscript/verify_all.py (commit 1579c20).
"""Exact reproduction attempt of the recorded code sweep.
Dependencies: numpy, sympy. All arithmetic is integer. Nonzero row sampling.
"""
import random, argparse
from collections import Counter
from itertools import combinations
from functools import lru_cache
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

def rank(xs):
    B={}
    for x in xs:
        x=int(x)
        while x:
            p=x.bit_length()-1
            if p in B:x^=B[p]
            else:B[p]=x;break
    return len(B)

def parity(x):return x.bit_count()&1

def costs(rows,n):
    r=len(rows);m=1<<r;words=[0]*m
    for x in range(1,m):
        b=x&-x;words[x]=words[x^b]^rows[b.bit_length()-1]
    cols=[sum(((row>>j)&1)<<i for i,row in enumerate(rows)) for j in range(n)]
    dual=[0]*(1<<n);checks=[]
    for x in range(1,1<<n):
        b=x&-x;dual[x]=dual[x^b]^cols[b.bit_length()-1]
        if not dual[x]:checks.append(x)
    hd=next(k for k in range(n+1) if rank(x for x in checks if x.bit_count()<=k)==n-r)
    z=np.arange(m);s=np.zeros((m,m),dtype=np.int16)
    for g,c in enumerate(words):
        d=np.full(m,n+1,dtype=np.int16);d[0]=0
        for j,a in enumerate(cols):d=np.minimum(d,d[z^a]+(0 if c>>j&1 else 1))
        s[g]=d+c.bit_count()
    eta=s.max(axis=1);he=next(k for k in range(n+1) if rank(g for g in range(1,m) if eta[g]<=k)==r)
    return words,s,eta,hd,he

@lru_cache(None)
def forms(r):
    m=1<<r;pairs=list(combinations(range(r),2))+[(i,i) for i in range(r)]
    f=np.arange(1<<len(pairs),dtype=np.uint32);A=np.zeros((len(f),r),dtype=np.uint8)
    for b,(i,j) in enumerate(pairs):
        on=((f>>b)&1).astype(np.uint8);A[:,i]^=on<<j
        if i!=j:A[:,j]^=on<<i
    out=np.zeros((len(f),m),dtype=np.uint8)
    for g in range(1,m):
        b=g&-g;out[:,g]=out[:,g^b]^A[:,b.bit_length()-1]
    return out,[np.uint64(sum(1<<g for g in range(1,m) if parity(g&h))) for h in range(1,m)]

def qcl(s,r,he):
    b,cross=forms(r);m=1<<r;vals=s[np.arange(m)[None,:],b];bits=np.left_shift(np.uint64(1),np.arange(m,dtype=np.uint64))
    for k in range(he-1,-1,-1):
        masks=np.sum(np.where(vals<=k,bits,0),axis=1,dtype=np.uint64)
        if any(not np.all(masks&h) for h in cross):return k+1
    return 0

def no_phase(pairs,m):
    cols=[]
    for g,v in pairs:
        for x in range(m):
            row=[0]*(m+1);row[x]=1;row[x^g]=-1;row[x^v]=-1;row[x^g^v]=1;row[-1]=1;cols.append(row)
    if not cols:return False
    A=Matrix(cols).T;u=Matrix([0]*m+[1])
    # (0,2) belongs to the lattice by translating any row by g.
    # The existence of an odd coefficient sum is equivalent to (0,1) in the lattice.
    return hermite_normal_form(A)==hermite_normal_form(A.row_join(u))

def certify(words,s,eta,k,r):
    m=1<<r
    if eta[0]>k:return False
    gen=[g for g in range(1,m) if eta[g]<=k]
    if rank(gen)!=r-1:return False
    H={0}
    for g in gen:H|={x^g for x in H}
    active=[g for g in range(1,m) if g not in H and np.any(s[g]<=k)]
    if not all(words[g]&words[y] for g in active for y in range(m) if y not in H):return False
    pairs=[(g,v) for g in active for v in H-{0} if all(s[g,l]<=k for l in range(m) if not parity(l&v))]
    return no_phase(pairs,m)

def run(draws=2500):
    rng=random.Random(5);c=Counter();unresolved=[]
    for draw in range(draws):
        n=rng.randint(5,10);r=rng.randint(3,min(5,n-2));rows=[rng.randint(1,(1<<n)-1) for _ in range(r)]
        if rank(rows)!=r:continue
        c['accepted']+=1;words,s,eta,hd,he=costs(rows,n);upper=max(hd,he)
        if upper==hd:c['dual threshold']+=1;continue
        lower=max(qcl(s,r,he),hd)
        if lower==upper:c['Clifford equals upper']+=1;continue
        c['gap']+=1;k=upper-1
        while k>=lower and certify(words,s,eta,k,r):k-=1
        if k<lower:c['gap closed']+=1
        else:c['unresolved']+=1;unresolved.append((n,r,rows,lower,k+1))
    print('Counts:',dict(c));print('Unresolved:',unresolved)
    if draws==2500:
        expected={'accepted':2290,'dual threshold':386,'Clifford equals upper':1797,'gap':107,'gap closed':104,'unresolved':3}
        print('PASS: all six recorded counts reproduced' if dict(c)==expected else 'Counts differ from original; report separately.')
    return c
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--draws',type=int,default=2500);run(p.parse_args().draws)
