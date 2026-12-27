"""Exact audits for the integrated statements. No third-party libraries required.
Index p=0 is an ideal generator. A bit in a support denotes a NONZERO coordinate.
"""
from collections import Counter
from itertools import combinations,product
from math import comb,prod
from pathlib import Path
import runpy
here=Path(__file__).resolve().parent
overlap=runpy.run_path(str(here/'check_overlap.py'))
taylor=overlap['taylor']
families=overlap['families']
optimize=overlap['optimize']
vd=runpy.run_path(str(here/'check_small.py'))['vd']

def blocks(lengths):
    return tuple(((1<<b)-1)<<sum(lengths[:i]) for i,b in enumerate(lengths))
def vert(mask,n):
    return [j for j in range(n) if (mask>>j)&1]
def inflated(H,r,t):
    options=[[sum(1<<i for i in a) for a in combinations(vert(B,sum(r)),t[j])]
             for j,B in enumerate(blocks(r))]
    return tuple(sorted(sum(c) for e in H for c in product(*(options[i] for i in vert(e,len(t))))))
def forecast(H,r,t,char):
    small=taylor(H,char)
    table={}
    for Q in range(1,1<<sum(r)):
        q=[(m&Q).bit_count() for m in blocks(r)]
        S=sum(1<<i for i,x in enumerate(q) if x)
        used=vert(S,len(t))
        if any(q[v]<t[v] for v in used): continue
        delta=sum(q[v]-t[v] for v in used)
        mult=prod(comb(q[v]-1,t[v]-1) for v in used)
        for (s,p),b in small.items():
            if s==S:
                table[Q,p+delta]=mult*b
    return table
def tables():
    count=Counter()
    for n in range(1,4):
        for H in families(n):
            for r in product(range(1,5),repeat=n):
                if sum(r)>7:continue
                for t in product(*(range(1,k+1) for k in r)):
                    J=inflated(H,r,t)
                    if len(J)>10: continue
                    for char in (0,2,3):
                        original=taylor(J,char)
                        predicted=forecast(H,r,t,char)
                        assert original==predicted,(H,r,t,char,predicted,original)
                        count[char]+=1
                        count['mult']+=int(max(original.values())>1)
    # A direct nontrivial multiplicity and an off-by-one control.
    table=taylor(inflated((1,),(4,),(2,)),2)
    assert table.get((15,2))==3 and table.get((15,3),0)==0
    assert table.get((1,0),0)==0
    # Characteristic-sensitive full supports, now with an actual expansion.
    base=tuple(63^sum(1<<(int(i)-1) for i in s)
               for s in '123 124 135 146 156 236 245 256 345 346'.split())
    for char in (0,2,3):
        H=inflated(base,(2,1,1,1,1,1),(2,1,1,1,1,1))
        full=taylor(H,char)
        assert full==forecast(base,(2,1,1,1,1,1),(2,1,1,1,1,1),char)
        assert full.get((127,2),0)==int(char==2)
    print('PASS expanded ideal Betti tables',dict(count),'plus 3 field-sensitive tables, shift and multiplicity controls',flush=True)

def connected(n,F):
    present=0
    for g in F: present |= g
    reached=present&-present
    while True:
        old=reached
        for g in F:
            if reached&g:reached|=g
        if old==reached:return reached==present

def actual(H,r,u):
    m=blocks(r)
    E=[vert(e,len(r)) for e in H]
    def scores(x):
        v=[(x&a).bit_count() for a in m]
        return [max(v[i] for i in e) for e in E]
    return optimize(sum(r),0,scores,u)

def topology_bound(n,F):
    # Formula for a complex of dimension <=2 using only connectivity of links
    # and the rank of the triangle boundary over F2. No tree or Betti routine.
    nvisible=len(set().union(*(vert(f,n) for f in F)))
    if nvisible==0:return n
    if nvisible==1 or not connected(n,F):return n-1
    if any(f.bit_count()==2 for f in F):return n-2
    e=set()
    for f in F:
        for a,b in combinations(vert(f,n),2):
            e.add((1<<a)|(1<<b))
    for v in range(n):
        faces=[g^(1<<v) for g in F if g>>v&1]
        m=0
        for g in faces:m|=g
        reached=m&-m
        for _ in range(n):
            for g in faces:
                if g&reached:reached|=g
        if m!=reached:return n-2
    rk=overlap['rank2'](sum(1<<edge for edge in e if edge&f==edge) for f in F)
    return n-2 if len(e)-nvisible+1-rk else n-3

def classification():
    count=Counter()
    for n in range(1,6):
        V=(1<<n)-1
        for H in families(n):
            F=tuple(sorted(V^e for e in H))
            if max(f.bit_count() for f in F)>3:continue
            visible=sum(any(f>>v&1 for f in F) for v in range(n))
            count['absent']+=int(visible<n)
            if not visible:expected=n
            elif visible==1 or not connected(n,F): expected=n-1
            elif all(f.bit_count()==3 for f in F) and vd(F):expected=n-3
            else:expected=n-2
            c,a,w=actual(H,(1,)*n,0)
            assert a==w==expected,(n,H,F,c,a,w,expected)
            # For this bounded enumeration compare over the binary field.
            alg=topology_bound(n,F)
            check=overlap['weighted'](taylor(H,2),(1,)*n)
            assert alg==check<=a
            count['unit']+=1
            count['strict_binary']+=int(alg<a)
            if n<=4:
                _,A,W=actual(H,(2,)*n,1)
                assert A==W==expected
                count['positive tolerance']+=1
    print('PASS rank at most three',dict(count),flush=True)

def heterogeneous():
    count=Counter()
    for n in range(2,5):
        for H in families(n):
            E=[vert(e,n) for e in H]
            for t in product((1,2),repeat=n):
                if len(set(t))==1:continue
                totals={sum(t[i] for i in e) for e in E}
                if len(totals)>1:continue
                b=next(iter(totals))
                m=blocks(t)
                F=tuple(sorted(((1<<sum(t))-1)^sum(m[i] for i in e) for e in E))
                ok=vd(F)
                for u in (0,1):
                    r=tuple(k+u for k in t)
                    if sum(r)>8:continue
                    c,a,w=actual(H,r,u)
                    assert c==b and (a==b)==ok and (w==b)==ok,(H,t,u,b,a,w,ok)
                    count[u,ok]+=1
    print('PASS mixed quotas at common width, (tolerance,VD)',dict(count),flush=True)
if __name__=='__main__':
    assert __debug__
    tables()
    classification()
    heterogeneous()
