"""Exact continuation certificate checker. Python >=3.10, standard library.
No code or numerical inputs from the generator are needed beyond the certificate.
A matrix is a tuple of four four-tuples of pairs of arbitrary-size Python integers.
"""
import itertools as it, json, sys
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
def require(x):
    if not x:raise ValueError("failed check")
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1])
def conj(a):return (a[0],-a[1])
def scale(a,s):return (s*a[0],s*a[1])
def total(L):
    a=b=0
    for x,y in L:a+=x;b+=y
    return (a,b)
def mat(f):return tuple(tuple(f(i,j)for j in range(4))for i in range(4))
def combine(items):
    items=list(items)
    return mat(lambda i,j:total(scale(m[i][j],s)for s,m in items))
def trace(A):return total(A[j][j]for j in range(4))
def inner(A,B):return total(mul(A[i][j],B[j][i])for i in range(4)for j in range(4))
def adj(A):return mat(lambda i,j:conj(A[j][i]))
def mm(A,B):return mat(lambda i,j:total(mul(A[i][r],B[r][j]) for r in range(4)))
z=(0,0)
I=mat(lambda i,j:(int(i==j),0))
A=(((1,1),(1,-1),z,z),((1,-1),(1,1),z,z),(z,z,(2,0),z),(z,z,z,z))
B=mat(lambda i,j:(2*int(i==0 and j==3),0))
@lru_cache(None)
def pull(M): # four times the adjoint, using integer Gaussian matrices
    return combine((1,mm(adj(k),mm(M,k)))for k in (A,B))
require(pull(I)==combine([(4,I)]))
def pauli(a,i,j):
    if a==0:return (int(i==j),0)
    if a==1:return (int(i!=j),0)
    if a==2:return (0,i-j)
    if a==3:return ((1-2*j)*int(i==j),0)
    raise ValueError("invalid Pauli")
@lru_cache(None)
def P(a,b):return mat(lambda i,j:mul(pauli(a,i//2,j//2),pauli(b,i%2,j%2)))
def sub(x,y):return x&y==x
def sg(x):return 1-2*(x.bit_count()%2)
def bit(i):return 1<<i
def sites(m):return {i for i in range(9)if m&bit(i)}
# Derive the code by its row and column parities.
lines=[sum(bit(j)for j in range(9) if j//3==r)for r in range(3)]
cols=[sum(bit(j)for j in range(9) if j%3==r)for r in range(3)]
codes=[k for k in range(512) if all(sg(k&w)==1 for w in lines+cols)]
T=[k for k in codes if k.bit_count()==6];R=[k for k in codes if k.bit_count()==4]
M=[k for k in range(512) if not any(sub(t,k)for t in T)]
require((len(M),len(T),len(R),len(codes))==(478,6,9,16))
for v in range(512):
    a=sum(sg(v&r)for r in R);t=sum(sg(v&g)for g in T)
    require(abs(3*t-a-1)==8)
for r in [None]+R:
    K=[sum(sg(v&g)for g in T)+(0 if r==None else sg(v&r))for v in range(512)]
    require(sum(K)==0)
    gap=F(sum(sum(sg(v&g)for g in T)*K[v]for v in range(512)),6*sum(map(abs,K)))
    require(gap==(F(4,9) if r is None else F(8,17)))
print("PASS static residual and indistinguishable pairs, half-gaps 4/9 and 8/17")
patterns={m:sum(bit(i)for i,r in enumerate(R)if sub(r,m))for m in M}
options=[m for m in M if patterns[m].bit_count()==3]
require(len(options)==24 and max(p.bit_count()for p in patterns.values())==3)
triples={tuple(sorted(v)) for v in it.combinations(options,3)
         if patterns[v[0]]|patterns[v[1]]|patterns[v[2]]==511}
pred=set()
for fam in (lines,cols):
    for ans in it.product(*[[511^f]+[(511^f)|bit(j) for j in sites(f)] for f in fam]):
        pred.add(tuple(sorted(ans)))
require(pred==triples and len(pred)==128)
good=[u for u in triples if all(m.bit_count()==7 for m in u)]
require(len(good)==54)
print("PASS static triple enumeration, 128 triples including 54 fully extended")
def target(q,v):
    return combine((3*sg(t&v),pull(P(int(t&1!=0),int(t&bit(q)!=0))))for t in T)
def observable(q,terms):
    out=[]
    for m,a,b,h in terms:
        require(all(type(x)==int for x in (m,a,b,h)))
        require(0<=m<512 and (m&(1|bit(q)))==0)
        out.append((m,h,P(a,b),m|int(a!=0)|(bit(q) if b else 0)))
    return out
def block(items,v):return combine((h*sg(m&v),P0)for m,h,P0,_ in items)
def permterms(S):
    for p in it.permutations(S):
        inv=sum(x>y for i,x in enumerate(p) for y in p[i+1:])
        yield (-1)**inv,list(zip(S,p))
allminors=[list(permterms(s)) for d in range(1,5) for s in it.combinations(range(4),d)]
def det(A,tab):
    re=0;im=0
    for sign,ps in tab:
        x,y=sign,0
        for i,j in ps:
            a,b=A[i][j];x,y=x*a-y*b,x*b+y*a
        re+=x;im+=y
    require(im==0)
    return re
count=0
def psd(A):
    global count
    require(A==adj(A))
    for m in allminors:
        require(det(A,m)>=0);count+=1
def read_cert():
    name=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("cert.json")
    return json.loads(name.read_text())
cert=read_cert()
require(sorted((case['second'],case['extra'])for case in cert['upper'])==
        [(3,-1),(4,3),(4,4),(4,5)])
for case in cert["upper"]:
    q,e,d=case["second"],case["extra"],case["scale"]
    require(type(d)==int and d>0)
    ms=[511^r for r in lines]
    if e!=-1:ms[1]|=bit(e)
    parts=observable(q,case["terms"])
    require(all(any(sub(s,r)for r in ms)for *_,s in parts))
    for v in range(512):
        if v&(1|bit(q)):continue
        err=combine([(d,target(q,v)),(-4,block(parts,v))])
        for s in (1,-1):psd(combine([(32*d,I),(s,err)]))
    print("PASS upper case",q,e,"scale",d,"terms",len(parts),"all 128 spectator blocks")
neg=cert["lower"]
parts=observable(4,neg["terms"])
# Row 1 unextended. Row 0 extension, if any, misses site 0. Row 2 arbitrary.
for e in [0,2,4]:
    for b in [0,64,128,256]:
        ms=[(511^lines[0])|e,511^lines[1],(511^lines[2])|b]
        require(all(not any(sub(s,r)for r in ms)for *_,s in parts))
trC=trK=trHK=0
for v in range(512):
    if v&17:continue
    L=neg['envelope'][str(v)]
    require(all(type(x)==int for a in L for x in a) and len(L)==16)
    E=mat(lambda i,j:tuple(L[4*i+j]));K=block(parts,v)
    for s in (1,-1):psd(combine([(1,E),(s,K)]))
    trC+=trace(E)[0];trK+=trace(K)[0];trHK+=inner(target(4,v),K)[0]
require(trC>0 and trK==0 and trHK>32*trC)
print('PASS lower pair, Tr(C), Tr(K), Tr(72 Phi*(T) K)',trC,trK,trHK)
print("certified half-gap",F(trHK,72*trC),"> 4/9")
require(count==19200)
print("PASS",count,"principal minors, all integer")
# Explicit check that permutations transport the upper cases to every extended triple
# and the lower pair to all remaining triples.
def gridmaps():
    for rows,columns in it.product(it.permutations(range(3)),repeat=2):
        for tr in [False,True]:
            yield [(3*columns[j]+rows[i] if tr else 3*rows[i]+columns[j])
                    for i,j in it.product(range(3),repeat=2)]
def move(k,g):return sum(bit(g[i]) for i in sites(k))
ub=set();lb=set()
for g in gridmaps():
    require({move(r,g)for r in R}==set(R) and {move(t,g)for t in T}==set(T))
    for a,b,c in it.product(*[sites(f)for f in lines]):
        masks=[(511^f)|bit(e)for f,e in zip(lines,(a,b,c))]
        key=tuple(sorted(move(m,g)for m in masks))
        # 0->1 is internal to a row. 0->3 uses no extra site.
        # 0->4 uses the extra site b of the second row.
        for q in [1,2,3,4]:ub.add((key,g[0],g[q]))
    for e,b in it.product([0,2,4],[0,64,128,256]):
        ms=[(511^lines[0])|e,511^lines[1],(511^lines[2])|b]
        lb.add(tuple(sorted(move(m,g)for m in ms)))
require(ub==set(it.product(good,range(9),range(9)))-{(u,i,i) for u in good for i in range(9)})
require(lb==triples-set(good))
print('PASS',len(ub),'choice/order combinations and',len(lb),'excluded triples')
print('PASS 128 -> 54, unrestricted states, exact marginals, at most one specified unconditioned call')
