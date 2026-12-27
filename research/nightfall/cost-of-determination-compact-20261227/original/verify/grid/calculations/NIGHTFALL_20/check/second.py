"""Separate replay of the full new price table. NumPy and Python integers.
This file imports neither the candidate generator nor the primary verifier.
It uses characteristic polynomials, GF(2) row/column parities, and a search
for a destructive erasure on each actual menu by branching on surviving tests.
"""
from pathlib import Path
import itertools as it, json,math,sys
from collections import Counter
from functools import lru_cache
import numpy as np
root=Path(__file__).resolve().parent
j=json.loads((Path(sys.argv[1]) if len(sys.argv)>1 else root/'thresholds.json').read_text())
other=json.loads((root.parent/'inputs/NIGHTFALL_Future_Observation_Audit/cert.json').read_text())
def ok(v):
    if not v:raise RuntimeError("invalid certificate")
def elems(mask):return frozenset(x for x in range(9) if mask>>x&1)
universe=[elems(x)for x in range(512)]
lines=[frozenset(i for i in range(9) if i//3==a)for a in range(3)]+[frozenset(range(a,9,3)) for a in range(3)]
allcode=[s for s in universe if all(len(s&l)%2==0 for l in lines)]
Z=[s for s in allcode if len(s)==6]
R=[s for s in allcode if len(s)==4]
U=[s for s in universe if all(not b<=s for b in Z)]
ok((len(U),len(R),len(Z))==(478,9,6))
P0=np.array([np.eye(2),[[0,1],[1,0]],[[0,-1j],[1j,0]],np.diag([1,-1])],complex)
G=np.array([[1+1j,1-1j,0,0],[1-1j,1+1j,0,0],[0,0,2,0],[0,0,0,0]],complex)
L=np.zeros((4,4),complex); L[0,3]=2
# Small Gaussian integers are represented exactly. Convert to Python integers
# before products of order two or higher in Newton's identities.
@lru_cache(None)
def terms(a,b):
    return np.kron(P0[a],P0[b])
@lru_cache(None)
def blocks(q):
    return [s for s in universe if 0 not in s and q not in s]
@lru_cache(None)
def sign(k,q):
    return np.array([(-1)**len(k&u) for u in blocks(q)])[:,None,None]
@lru_cache(None)
def Y(q):
    t=sum(terms(int(0 in m),int(q in m))*sign(m,q) for m in Z)
    return 3*(G.conj().T@t@G+L.conj().T@t@L)
def K(q,x):
    ok(sum(abs(h)for _,_,_,h in x)<10**10)
    return sum(h*terms(a,b)*sign(elems(m),q)for m,a,b,h in x)
def psd(M):
    ok(np.array_equal(M,M.conj().transpose(0,2,1))and np.max(abs(M))<10**10)
    ok(np.array_equal(M.real,np.rint(M.real))and np.array_equal(M.imag,np.rint(M.imag)))
    a=M.real.astype(np.int64).astype(object);b=M.imag.astype(np.int64).astype(object)
    c,d=a,b
    p=[None]
    s=[1]
    for m in range(1,5):
        ok(not d.trace(axis1=1,axis2=2).any());p.append(c.trace(axis1=1,axis2=2))
        coeff=sum((-1)**(i-1)*s[m-i]*p[i] for i in range(1,m+1))
        ok((coeff>=0).all()and not (coeff%m).any())
        s.append(coeff//m)
        if m!=4:c,d=c@a-d@b,c@b+d@a
    # Hermitian, all elementary symmetric functions nonnegative. det(tI+M)
    # is strictly positive for t>0, so no negative eigenvalue exists.
def supp(q,ts):
    return frozenset(elems(m)|({0} if a else set())|({q} if b else set())for m,a,b,h in ts if h)
lower=j['lower'];k=K(4,lower['terms'])
C=np.stack([np.array([x+1j*y for x,y in lower['envelope'][str(sum(1<<i for i in s))]]).reshape(4,4)for s in blocks(4)])
psd(C+k);psd(C-k)
def tr(x):return int(x.trace(axis1=1,axis2=2).sum().real)
ok(tr(k)==0 and tr(C)==101430080 and tr(k@Y(4))==3246348288 and tr(k@Y(4))>32*tr(C))
def transforms():
    # Generate the rook-graph isometries from images of 1,2,4.
    for A in range(9):
        near=[l-{A} for l in lines if A in l]
        for r,c in it.permutations(near):
            for u,v in it.product(it.permutations(r),it.permutations(c)):
                def cross(i,w):
                    return next(x for x in range(9)if x!=A and any({x,i}<=l for l in lines)and any({x,w}<=l for l in lines))
                a,b=u; e,f=v
                yield (A,a,b,e,cross(e,a),cross(e,b),f,cross(f,a),cross(f,b))
def mv(p,a):return frozenset(p[i]for i in a)
perms=list(transforms());ok(len(set(perms))==72)
demands=set()
for p in perms:
    S=[mv(p,w) for w in supp(4,lower['terms'])]
    demands.add(frozenset(a for a in U if any(w<=a for w in S)))
ok(len(demands)==36)
info={a:(sum(r<=a for r in R),sum(a in d for d in demands))for a in U}
opts=[a for a in U if info[a][1]==10]
sets=[set(i for i,d in enumerate(demands) if a in d)for a in opts]
ok(max(len(a|b|c|d)for a,b,c,d in it.combinations(sets,4))<36)
proj={frozenset(a for a in d if info[a][0]==0)for d in demands}
ok(len(proj)==36)
blocks4={frozenset().union(*(s for s in proj if v in s))for v in U if info[v]==(0,3)}
ok(all(len(b)==4 for b in blocks4) and len(blocks4)==9)
for i in (1,2):
    ok(all(min(len(v)for k0 in range(5)for v in it.combinations(b,k0)
         if all(len(set(v)&s)>=i for s in proj if s<=b))==i+1 for b in blocks4))
print('PASS lower and projected block requirements')
candidates={1:{frozenset((r|{0,1}) if r&{0,1} else r for r in R)},4:set()}
for w in other['upper']+j['upper']:
    q=w['second'];m=w['scale'];H=m*Y(q)-4*K(q,w['terms'])
    for s in [1,-1]:psd(32*m*np.eye(4)+s*H)
    for p in perms:
        if p[0]==0 and p[q]in candidates:
            candidates[p[q]].add(frozenset(mv(p,t)for t in supp(q,w['terms'])))
print('PASS independent 4 by 4 spectral tests by integer characteristic polynomials',flush=True)
def frontier(items):
    out=[]
    for v in sorted(items,key=int.bit_count):
        if not any((t&v)==t for t in out):out.append(v)
    return tuple(out)
def prove(u,family,q):
    bits={t:sum(1<<i for i,a in enumerate(u)if t<=a)for t in set().union(*family)}
    clauses=set()
    for g in family:
        b={bits[t]for t in g if bits[t].bit_count()<q}
        if 0 in b:continue
        if not b:return 1
        clauses.add(frontier(b))
    constraints=sorted(clauses,key=lambda e:(len(e),-min(t.bit_count()for t in e)))
    @lru_cache(maxsize=None)
    def search(gone):
        nonlocal steps
        steps+=1
        best=None
        for o in constraints:
            if any(s&gone==s for s in o):continue
            nexts={s|gone for s in o if (s|gone).bit_count()<q}
            if not nexts:return True
            if best is None or len(nexts)<len(best):best=nexts
            if len(best)==1:break
        if best is None:return False
        return all(search(k)for k in best)
    steps=0
    ok(search(0));search.cache_clear()
    return steps
total=0
for a,grp in candidates.items():
    for n,menu in j['menus'].items():
        q=int(n); regs=[elems(k)for k in menu]
        ok(min(sum(r<=m for m in regs)for r in R)>=q)
        samples={tuple(sorted((mv(p,w)for w in regs),key=lambda t:sum(1<<x for x in t)))for p in perms}
        for u in samples:total+=prove(u,grp,q)
        print("PASS",a,q,len(menu),len(samples),total,flush=True)
print("PASS independent deletion search",total,"nodes")
