#!/usr/bin/env python3
"""Finite falsifiers, not proofs. Gaussian integers represented by pairs."""
from itertools import combinations,product
from collections import Counter,defaultdict
from fractions import Fraction as F
from math import isqrt,comb
import random

def add(x,y): return (x[0]+y[0],x[1]+y[1])
def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def conj(x): return (x[0],-x[1])
def sq(x): return x[0]**2+x[1]**2
def sm(xs):
    a=b=0
    for x,y in xs: a+=x;b+=y
    return a,b

def xor(xs):
    z=0
    for x in xs:z^=x
    return z

def patterns(t):
    z=xor(t); assert z
    pairs=sum(t[i]==t[j] for i,j in combinations(range(4),2))
    triples=sum(t[i]==t[j]==t[k] for i,j,k in combinations(range(4),3))
    B=len(set(t))<4
    E=[all(t) and xor(t[j] for j in range(4) if j!=i)==0 for i in range(4)]
    C=all(t) and len(set(t))==4 and any(E)
    c=Counter(t); Rstar=all(t) and sorted(c.values())==[1,1,2] and xor(c)==0
    A=not B and not C
    assert int(B)==pairs-2*triples
    assert sum(E)==int(C)+2*int(Rstar)
    if Rstar: assert c[z]==2
    return A,B,C,Rstar,E

def identities():
    n=0
    for m in range(128):
        D=[0]+[i for i in range(1,8) if m>>(i-1)&1]
        M=max([1]+list(Counter(a^b for a,b in product(D,repeat=2) if a!=b).values()))
        counts=Counter()
        for t in product(D,repeat=4):
            if xor(t)==0:continue
            n+=1
            *_,r,E=patterns(t)
            if r: counts[xor(t)]+=1
        assert max(counts.values(),default=0)<=6*M
    print('Nonzero-frequency tuple checks across 128 label sets:',n)
    # Negative controls: pair Mobius at zero; missing overlap factor.
    t=(1,1,2,2); assert len(set(t))<4 and sum(t[i]==t[j] for i,j in combinations(range(4),2))==2
    assert sum(patterns((1,1,2,3))[-1])==2

def physical():
    rng=random.Random(20261124); cases=0; corrections=0; groups=0; noncommuting=0
    phases=[(1,0),(-1,0),(0,1),(0,-1)]
    for trial in range(16):
        n=8; D=list(range(5)); labels=[0,1,2,3,4]+[rng.choice(D) for _ in range(3)];rng.shuffle(labels)
        # U = two 4x4 Hadamard blocks /2, permuted with independent complex phases.
        perm=list(range(n));rng.shuffle(perm); rp=[rng.choice(phases) for _ in range(n)];cp=[rng.choice(phases) for _ in range(n)]
        U=[[mul(mul(rp[i],cp[j]),((-1)**((perm[i]%4 & j%4).bit_count()),0)) if perm[i]//4==j//4 else (0,0) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(n): assert sm(mul(conj(U[k][i]),U[k][j]) for k in range(n))==(4*int(i==j),0)
        psi=[rng.choice(phases+[(0,0)]) for _ in range(n)];S=sum(map(sq,psi));assert S
        v=[rng.choice(phases) if i in (0,1,2,3) else (0,0) for i in range(n)]
        # P=(I+ vv*/4)/2; numerator is 4I+vv*, denominator 8.
        P=[[add((4*int(i==j),0),mul(v[i],conj(v[j]))) for j in range(n)] for i in range(n)]
        noncommuting+=any(labels[i]!=labels[j] and sq(P[i][j]) for i in range(n) for j in range(n))
        t={(a,b):[sm(mul(U[i][j],psi[j]) for j in range(n) if labels[j]==a) if labels[i]==b else (0,0) for i in range(n)] for a,b in product(D,repeat=2)}
        p={a:F(sum(sq(psi[j]) for j in range(n) if labels[j]==a),S) for a in D}
        q={b:F(sum(sq(x) for a in D for x in t[a,b]),4*S) for b in D};assert sum(p.values())==sum(q.values())==1
        Pt={ab:[sm(mul(P[i][j],w[j]) for j in range(n)) for i in range(n)] for ab,w in t.items()}
        coef={(a,b,c,d):sm(mul(conj(x),y) for x,y in zip(t[c,d],Pt[a,b])) for a,b,c,d in product(D,repeat=4)}
        den=32*S; M=max(Counter(a^b for a,b in product(D,repeat=2) if a!=b).values())
        for eta in [F(1,8),F(1,4),F(1,2),F(3,4)]:
            H=[a for a in D[1:] if p[a]>=eta or q[a]>=eta]; W={0}
            for a in H:W|={x^a for x in W}
            light=lambda t,i: (p if i%2==0 else q)[t[i]]<eta
            for i in range(4): assert F(sum(sq(c) for t,c in coef.items() if light(t,i)),den**2)<=eta
            out=[(t,c) for t,c in coef.items() if xor(t) not in W]
            renergy=0; egroup=[defaultdict(lambda:(0,0)) for _ in range(4)]
            bgroup=[defaultdict(lambda:(0,0)) for _ in range(6)]
            for t,c in out:
                A,B,C,R,E=patterns(t)
                if R:
                    assert sum(light(t,i) for i in range(4))>=2
                    renergy+=sq(c);corrections+=1
                for i,vv in enumerate(E):
                    if vv:egroup[i][xor(t)]=add(egroup[i][xor(t)],c)
                for i,(j,k) in enumerate(combinations(range(4),2)):
                    if t[j]==t[k]:
                        survivors=tuple(t[h] for h in range(4) if h not in (j,k))
                        bgroup[i][survivors]=add(bgroup[i][survivors],c)
            assert F(renergy,den**2)<=2*eta
            for g in egroup:assert F(sum(map(sq,g.values())),den**2)<=M*eta;groups+=1
            for g in bgroup:assert F(sum(map(sq,g.values())),den**2)<=2*eta;groups+=1
            cases+=1
    assert corrections and noncommuting
    print('Exact complex physical models:',16,'noncommuting:',noncommuting,'threshold cases:',cases,'group tests:',groups,'outside correction tuples:',corrections)

def tensor(a,b,d):
    return xor(b<<(d*i) for i in range(a.bit_length()) if a>>i&1)
def rows(q,L):
    r=[1];d=1
    for _ in range(L):r=[tensor(a,b,q) for a in r for b in range(1,1<<q)];d*=q
    assert len(set(r))==len(r);return r

def tensors():
    for q,L in [(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(4,1),(4,2)]:
        R=rows(q,L);D=[0]+R
        M=max(Counter(a^b for a,b in product(D,repeat=2) if a!=b).values());assert M==2*L*((1<<(q-1))-1)+2
        if len(R)<=81:
            freq=Counter()
            for t in combinations(D,4):
                z=xor(t)
                if z and patterns(t)[0]:freq[z]+=24
            K=max(freq.values(),default=1);N=1+4*((1<<q)-1)**6
            assert K<=52*N*N*min(N,M)*sum(comb(L,j) for j in range(min(3,L)+1))
            if L>=3:assert K>=24*comb(L,3)
            print('Tensor q,L,M,K:',q,L,M,K)
        else:print('Tensor q,L,M:',q,L,M)

def crossover():
    # Fixed precision integer intervals for sqrt, then exact rational comparison.
    N=2917;scale=10**8;first=None
    for L in range(1,61):
        M=2*L+2;K=52*N*N*min(N,M)*sum(comb(L,j) for j in range(min(3,L)+1));
        k=isqrt(K*scale**2);m=isqrt(M*scale**2)
        lo=128*F((2*k+28*m)**2,scale**2);hi=128*F((2*(k+1)+28*(m+1))**2,scale**2)
        ceilhi=-(-hi.numerator//hi.denominator)
        if ceilhi<2**L:first=L;break
        assert lo>2**L-1
    assert first==60
    print('First strict crossover at eps=delta=1/4:',first)
    print('Ceiling upper enclosure:',ceilhi,'basis:',2**first)
if __name__=='__main__':identities();physical();tensors();crossover();print('PASS')
