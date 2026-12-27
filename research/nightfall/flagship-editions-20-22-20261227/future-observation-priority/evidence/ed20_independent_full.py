"""Independent integer Schur-complement verifier of Edition 20 Theorem B.
Reads only certificate data. Does not import author checkers."""
from pathlib import Path
import itertools as it, json, collections
from fractions import Fraction
import numpy as np
root=Path(__file__).parent/'source/NIGHTFALL_20'
data=json.loads((root/'check/thresholds.json').read_text())
old=json.loads((root/'inputs/NIGHTFALL_Future_Observation_Audit/cert.json').read_text())
# Integer Pauli factors, and integer (2x) Kraus operators.
P=[np.array(x,complex) for x in ([[1,0],[0,1]],[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
p2={(i,j):np.kron(P[i],P[j]) for i in range(4) for j in range(4)}
A=np.array([[1+1j,1-1j,0,0],[1-1j,1+1j,0,0],[0,0,2,0],[0,0,0,0]],complex)
B=np.zeros((4,4),complex);B[0,3]=2
I=np.eye(4,dtype=complex)
def pairs(x):return [(int(a.real),int(a.imag)) for a in x]
def product(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def minus(a,b):return (a[0]-b[0],a[1]-b[1])
def psd(M):
    # Exact integer Gaussian Schur recursion: for a positive pivot p,
    # PSD iff remaining p*M - column*row is PSD. Zero diagonal requires
    # a zero row/column; no division, determinants or eigenvalues used.
    assert np.max(np.abs(M))<2**40 and np.all(M.real==np.rint(M.real)) and np.all(M.imag==np.rint(M.imag))
    G=[pairs(row) for row in M]
    while G:
        n=len(G)
        for i in range(n):
            if G[i][i][1] or G[i][i][0]<0:return False
            for j in range(n):
                if G[i][j]!=(G[j][i][0],-G[j][i][1]):return False
        for i in range(n):
            if G[i][i][0]==0 and any(x!=(0,0) for x in G[i]):return False
        q=next((i for i in range(n) if G[i][i][0]>0),None)
        if q is None:return True
        p=G[q][q][0];inds=[i for i in range(n) if i!=q]
        G=[[minus((p*G[i][j][0],p*G[i][j][1]),product(G[i][q],G[q][j])) for j in inds]for i in inds]
    return True
# All nonzero row/column-even subsets, independent of omitted-cell formula.
U=[frozenset(i for i in range(9)if m>>i&1)for m in range(512)]
lines=[frozenset(range(3*r,3*r+3))for r in range(3)]+[frozenset(range(c,9,3))for c in range(3)]
E=[s for s in U if all(len(s&l)%2==0 for l in lines)]
R=[s for s in E if len(s)==4];T=[s for s in E if len(s)==6]
M=[s for s in U if not any(t<=s for t in T)]
assert (len(M),len(R),len(T))==(478,9,6)
def sign(s,t):return (-1)**len(s&t)
def block_target(q,v):
    # T is 1/6 times sum; scale by 72 and use twice-Kraus.
    X=sum((sign(t,v)*p2[(int(0 in t),int(q in t))] for t in T),np.zeros((4,4),complex))
    return 3*(A.conj().T@X@A+B.conj().T@X@B)
def state_terms(q,terms,v):
    S=np.zeros((4,4),complex)
    for mask,a,b,k in terms:
        s=U[mask];assert 0 not in s and q not in s and type(k)==int
        S+=k*sign(s,v)*p2[a,b]
    return S
def support(q,ts):
    return frozenset(U[m]|({0} if a else set())|({q} if b else set()) for m,a,b,k in ts if k)
def subs(q):return [v for v in U if 0 not in v and q not in v]
def trace_int(M):
    v=np.trace(M);assert v.imag==0 and v.real==int(v.real) and abs(v.real)<2**53
    return int(v.real)
npsd=0; lower=data['lower']; csum=ksum=gap=0
for v in subs(4):
    m=sum(1<<i for i in v)
    C=np.array([a+1j*b for a,b in lower['envelope'][str(m)]],complex).reshape(4,4)
    K=state_terms(4,lower['terms'],v)
    for s in (-1,1):assert psd(C+s*K);npsd+=1
    csum+=trace_int(C);ksum+=trace_int(K);gap+=trace_int(block_target(4,v)@K)
assert ksum==0 and csum==101430080 and gap==3246348288
assert Fraction(gap,72*csum)==Fraction(2113508,4754535)>Fraction(4,9)
print('Independent lower exact Schur PSD: trace',csum,ksum,'scaled gap',gap, 'half-gap',Fraction(gap,72*csum),flush=True)
perms=set()
for r,c in it.product(it.permutations(range(3)),repeat=2):
    for tr in (False,True):perms.add(tuple(3*(c[j]if tr else r[i])+(r[i]if tr else c[j]) for i,j in it.product(range(3),repeat=2)))
assert len(perms)==72
def moved(t,p):return frozenset(p[i] for i in t)
S=support(4,lower['terms'])
cuts=set(frozenset(i for i,a in enumerate(M) if any(moved(t,p)<=a for t in S))for p in perms)
assert len(cuts)==36 and {len(x) for x in cuts}=={23}
cuts=list(cuts); degrees=[(sum(r<=a for r in R),sum(i in x for x in cuts)) for i,a in enumerate(M)]
assert collections.Counter(degrees)=={(3,12):18,(3,0):6,(1,10):36,(1,3):36,(1,4):9,(1,0):45,(0,3):36,(0,0):292}
D=[sum(1<<j for j,x in enumerate(cuts) if i in x) for i,z in enumerate(degrees) if z==(1,10)]
cnt=0;maxunion=0
for a,b,c,d in it.combinations(D,4):
    n=(a|b|c|d).bit_count();maxunion=max(n,maxunion);assert n<36;cnt+=1
assert cnt==58905
dark={i for i,z in enumerate(degrees)if z[0]==0}
triples={x&dark for x in cuts};assert len(triples)==36 and all(len(x)==3 for x in triples)
components=[]
while triples:
    a=next(iter(triples));component=set(a);seen=set()
    while True:
        q={x for x in triples if x&component}
        if q==seen:break
        seen=q;component.update(*q)
    assert len(component)==4 and seen=={frozenset(x)for x in it.combinations(component,3)}
    triples-=seen;components.append(component)
assert len(components)==9
print('Independent lower incidence,',cnt,'four-column unions, maximum union',maxunion,'nine complete triple blocks',flush=True)
# Validate all upper scores via different PSD algorithm.
families={1:{frozenset((r|{0,1}) if r&{0,1} else r for r in R)},4:set()}
for w in old['upper']+data['upper']:
    q=w['second'];d=w['scale'];assert d>0 and int(d)==d
    for v in subs(q):
        H=d*block_target(q,v)-4*state_terms(q,w['terms'],v)
        for s in (-1,1):assert psd(32*d*I+s*H);npsd+=1
    supp=support(q,w['terms'])
    for p in perms:
        if p[0]==0 and p[q] in families:
            families[p[q]].add(frozenset(moved(t,p)for t in supp))
assert npsd==26880
print('Independent integer Schur tests:',npsd,'PSD matrices',flush=True)
# Independent dynamic programming: each score is disabled by a term's
# purchased covering set. Successive union closure only tracks deletions
# below q, removes supersets. Do this on the actual menu rather than the
# global region universe; no candidate author routines called.
def antichain(A):
    keep=[]
    for d in sorted(set(A),key=lambda d:(d.bit_count(),d)):
        if not any(k&d==k for k in keep):keep.append(d)
    return keep
def prove(menu,grp,q):
    opts=[]
    for S in grp:
        O=antichain(sum(1<<i for i,t in enumerate(menu) if s<=t) for s in S)
        O=[a for a in O if a.bit_count()<q]
        if 0 in O:continue
        if not O:return True
        opts.append(O)
    states=[0]
    for O in sorted(opts,key=lambda t:(len(t),-min(a.bit_count()for a in t))):
        states=antichain(a|b for a in states for b in O if (a|b).bit_count()<q)
        if not states:return True
    return False
for q in range(1,23):
    menu=[U[n] for n in data['menus'][str(q)]]
    assert min(sum(r<=t for t in menu)for r in R)>=q
    unique={tuple(sorted((moved(t,p)for t in menu),key=lambda s:sum(1<<i for i in s)))for p in perms}
    for port,group in families.items():
        for v in unique:assert prove(v,group,q)
    print('Independent actual-menu antichain DP:',q,len(menu),len(unique),'orientations; both representatives',flush=True)
print('PASS targeted independent lower, upper spectra, all 22 budget survival')
