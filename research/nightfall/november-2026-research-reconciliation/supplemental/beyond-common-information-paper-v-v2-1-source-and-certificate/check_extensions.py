#!/usr/bin/env python3
"""Exact finite checks of the v2 graph, signed-amplitude and quotient extensions.
No floating point. Finite regression only; not a general proof or Lean receipt.
"""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter, defaultdict
from math import comb, factorial

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mv(A,v):return tuple(dot(a,v) for a in A)
def avg(vs):return tuple(sum(x)/len(vs) for x in zip(*vs))
def norm2(v):return dot(v,v)
def xor(seq):
    r=0
    for x in seq:r^=x
    return r

def graph_checks():
    for L in range(4,8):
        E=set()
        for i,j in product(range(L),repeat=2):
            u=i*L+j
            for a,b in [(1,0),(0,1),(1,1)]:
                v=((i+a)%L)*L+(j+b)%L
                E.add(tuple(sorted((u,v))))
        assert len(E)==3*L*L
        R=[(1<<u)^(1<<v) for u,v in sorted(E)];D=[0]+R
        M=max(Counter(a^b for a,b in product(D,repeat=2) if a!=b).values());assert M==6
        assert all(sum(v in edge for edge in E)==6 for v in range(L*L))
        if L<=5:
            # Exact distinct-slot primitive four-fibers; independence by XOR enumeration.
            C=Counter()
            for t in combinations(D,4):
                z=xor(t)
                if not z:continue
                support=[a for a in t if a]
                # Distinct, nonzero edges: only three- or four-edge dependence possible.
                if any(xor(u)==0 for u in combinations(support,3)):continue
                C[z]+=24
            K=max(C.values(),default=1)
            B=4*6*sum(6**j for j in range(5))
            assert K<=sum(factorial(4)//factorial(4-h)*comb(B,h) for h in range(1,5))
            print('torus',L,'M',M,'K distinct slots',K)
        else:print('torus',L,'M',M)
    # Check primitive supports/forest equivalence and localization on every graph on 4 vertices.
    possible=list(combinations(range(4),2));count=0
    for mask in range(1<<len(possible)):
        E=[e for i,e in enumerate(possible) if mask>>i&1]
        for h in range(1,min(4,len(E))+1):
            for edges in combinations(E,h):
                rows=[(1<<u)^(1<<v) for u,v in edges]
                independent=len({xor(a for i,a in enumerate(rows) if m>>i&1) for m in range(1<<h)})==1<<h
                parent=list(range(4))
                def root(i):
                    while parent[i]!=i:i=parent[i]
                    return i
                forest=True
                for u,v in edges:
                    u,v=root(u),root(v)
                    if u==v:forest=False;break
                    parent[u]=v
                assert independent==forest
                if forest:
                    z=xor(rows);N={i for i in range(4) if z>>i&1}
                    for _ in range(h):N|={v for u,v in E+[(v,u) for u,v in E] if u in N}
                    assert all(u in N and v in N for u,v in edges)
                count+=1
    print('primitive forest checks',count)

def amplitude_checks():
    # A real rational four-sector normalized two-query circuit, signed retained
    # amplitude with exact square roots 1/2,1/4,0,1/2; J has both signs.
    D=(0,1,2,3);n=4
    psi=(F(1,2),)*4
    v=(1,2,3,4);U=tuple(tuple(F(i==j)-F(2*v[i]*v[j],dot(v,v)) for j in D) for i in D)
    assert all(dot(a,b)==int(i==j) for i,a in enumerate(U) for j,b in enumerate(U))
    d=(F(1,2),F(1,4),F(0),F(1,2));J=(1,-1,0,-1)
    B=tuple(j*x*x for j,x in zip(J,d));t=sum(map(abs,B));assert t==F(9,16)
    lam=F(1,2);assert all(0<=lam+b<=1 for b in B)
    chi=lambda a,s:(-1)**((a&s).bit_count()%2)
    c={(a,b):tuple(d[i]*U[i][a]*psi[a] if i==b else F(0) for i in D) for a,b in product(D,repeat=2)}
    Fs={s:tuple(d[i]*chi(i,s)*x for i,x in enumerate(mv(U,tuple(chi(i,s)*psi[i] for i in D)))) for s in D}
    for s in D:
        assert Fs[s]==tuple(sum(chi(a^b,s)*c[a,b][i] for a,b in c) for i in D)
    p=tuple(x*x for x in psi);h=tuple(x*x for x in d);M=4
    tests=0
    for ea,eb in product([F(1,8),F(1,4),F(1,2),F(1)],[F(1,32),F(1,8),F(1,2),F(1)]):
        H=tuple(a for a in D if a and (p[a]>=ea or h[a]>=eb));W={0}
        for a in H:W|={w^a for w in W}
        assert sum(norm2(v) for (a,b),v in c.items() if p[a]<ea)<=ea*t
        assert sum(norm2(v) for (a,b),v in c.items() if h[b]<eb)<=eb
        FW={s:avg([Fs[x] for x in D if all(chi(a,s)==chi(a,x) for a in H)]) for s in D}
        err=sum(norm2(tuple(a-b for a,b in zip(Fs[s],FW[s]))) for s in D)/4
        assert err<=M*(t*ea+eb)
        for s in D:
            f=lam+sum(j*x*x for j,x in zip(J,Fs[s]));g=lam+sum(j*x*x for j,x in zip(J,FW[s]));g=min(F(1),max(F(0),g))
            assert (f-g)**2<=4*norm2(tuple(a-b for a,b in zip(Fs[s],FW[s])))
        tests+=1
    # Soft truncation: original centered eigenvalues and exact soft trace.
    original=(F(7,20),F(-13,80),F(1,20),F(-7,20));k=F(1,10)
    soft=tuple((1 if x>=0 else -1)*max(F(0),abs(x)-k) for x in original)
    assert soft==B and max(abs(a-b) for a,b in zip(original,soft))<=k
    print('signed amplitude threshold checks',tests,'soft trace',t)
    # Reproduce archived two-active-query witness with independent rational elimination.
    R=[1]
    for j in range(2):R=[r*t for t in (1,2**(2**j),1+2**(2**j)) for r in R]
    D=[0]+R;n=len(D);assert n==10
    v=tuple(range(1,n+1));psi=(F(4,5),)+(F(-1,5),)*(n-1)
    states=[];vals=set()
    for s in range(16):
        x=tuple(chi(a,s)*b for a,b in zip(D,psi));coeff=2*dot(v,x)/dot(v,v)
        y=tuple(chi(a,s)*(b-coeff*w) for a,b,w in zip(D,x,v));assert norm2(y)==1
        assert sum(-y[i]*y[i+1]+y[i+1]*y[i] for i in range(0,n,2))==0
        states.append(y);vals.add(F(1,2)+y[0]**2/8)
    basis={}
    for row in states:
        z=list(row)
        for i,b in sorted(basis.items()):
            z=[a-z[i]*c for a,c in zip(z,b)]
        j=next((i for i,a in enumerate(z) if a),None)
        if j is not None:basis[j]=[a/z[j] for a in z]
    assert len(basis)==n and len(vals)==11
    assert F(n,4)-F(1,8)==F(19,8)
    print('equivalent effect checks',len(states),'state span',len(basis),'distinct values',len(vals),'certificate ratio >=',2*n-1)

def quotient_checks():
    # R spans F2^4, condition on r=2; verify representative sign compilation
    # for each character and every possible original secret.
    D=tuple(range(16)); W={0,1,2,3}; representatives={a&12:a for a in D if a&3==1}
    chi=lambda a,s:(-1)**((a&s).bit_count()%2)
    count=0
    for s in D:
        s0=s&3;t=s^s0
        for a in D:
            b=representatives[a&12]
            assert chi(a,s)==chi(a,s0)*chi(b,s)*chi(b,s0)
            count+=1
    print('paid quotient representative checks',count)

if __name__=='__main__':
    graph_checks();amplitude_checks();quotient_checks();print('PASS')
