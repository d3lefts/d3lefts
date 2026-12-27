"""Exact check for the intervention and failures theorem. Only standard Python 3.10+.
Run from any directory after unpacking the five companion archives. 
Includes a self-contained copy of the elementary Gaussian-integer matrix routines
from the Future Observation witness checker, so no other code is executed.
"""
import itertools as it,json,sys,collections
from fractions import Fraction
from pathlib import Path
from functools import lru_cache
D=Path(__file__).resolve().parent
def need(x,s):
    if not x:raise ValueError(s)
def require(x):need(x,'matrix test or supported observable input')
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

def shift(t,p):
    return sum(1<<p[i] for i in sites(t))
def grids():
    for r,c in it.product(it.permutations(range(3)),repeat=2):
        for flip in (False,True):
            yield tuple(c[j]*3+r[i] if flip else r[i]*3+c[j] for i,j in it.product(range(3),repeat=2))
V=set(range(9))
R=[sum(1<<i for i in V if i//3!=r and i%3!=c) for r,c in it.product(range(3),repeat=2)]
T=[511^sum(1<<(3*i+j)for i,j in enumerate(p))for p in it.permutations(range(3))]
M=[k for k in range(512)if not any(sub(t,k) for t in T)]
actions=[(p,tuple(shift(t,p)for t in range(512)))for p in grids()]
for p,perm in actions:
    need({perm[t]for t in R}==set(R) and {perm[t]for t in T}==set(T),'symmetry')
def signal(terms,v):return block(terms,v)
def lower(case):
    k=observable(4,case['terms'])
    Ctrace=Ktrace=gap=0
    for v in range(512):
        if v&17:continue
        L=case['envelope'][str(v)]
        require(len(L)==16 and all(len(a)==2 and all(type(i) is int for i in a) for a in L))
        C=mat(lambda i,j:tuple(L[i*4+j]))
        kv=signal(k,v)
        for sign in (1,-1):psd(combine([(1,C),(sign,kv)]))
        Ctrace+=trace(C)[0];Ktrace+=trace(kv)[0];gap+=inner(target(4,v),kv)[0]
    need(Ctrace>0 and Ktrace==0 and gap>32*Ctrace,'strict lower gap')
    print('tr C, tr K, tr(72 Phi*(T) K)',Ctrace,Ktrace,gap)
    print('lower state pair, terms',len(k),'half-gap',Fraction(gap,72*Ctrace),'> 4/9')
    disturbed={m for m in M if any(h and sub(a,m)for _,h,_,a in k)}
    cuts={frozenset(perm[m]for m in disturbed) for _,perm in actions}
    need(len(cuts)==36 and set(map(len,cuts))=={23},'dynamic cuts')
    print('separating reports of representative',sorted(disturbed))
    return cuts
def lower_count(cuts):
    # Identity uses the exact D+X_R witnesses. Check their half-gap and the uniform bound.
    f=[sum(sg(v&t) for t in T)for v in range(512)]
    need(all(abs(3*f[v]-1-sum(sg(v&r)for r in R))==8 for v in range(512)),'identity estimate')
    for r in [None]+R:
        k=[u+(0 if r is None else sg(v&r))for v,u in enumerate(f)]
        need(sum(k)==0 and Fraction(sum(x*y for x,y in zip(f,k)),6*sum(map(abs,k)))==
             (Fraction(4,9) if r is None else Fraction(8,17)),'identity half-gap')
    st=[{m for m in M if sub(r,m)} for r in R]
    need(set(map(len,st))=={22},'rectangle count')
    cap={x:(sum(x in s for s in st),sum(x in s for s in cuts))for x in M}
    hist=collections.Counter(cap.values())
    print("incidences (static, one-call)",sorted(hist.items()))
    need(hist=={(3,12):18,(3,0):6,(1,10):36,(1,3):36,(1,4):9,(1,0):45,(0,3):36,(0,0):292},'capacities')
    # q=7,8,9. Explore all cheaper numerical compositions.
    for q,goal in [(7,25),(8,30),(9,35)]:
        feasible=[]
        for a,b in it.product(range(19),range(7)):
            for j in range(goal-a-b):
                if 3*(a+b)+j>=9*q and 12*a+10*j>=36*q:feasible.append((a,b,j))
        need(feasible==([(18,2,4)] if q==7 else []),'middle lower')
    # Last four must have degree 10. All other nonstrips have degree <=4.
    opts=[sum(1<<i for i,c in enumerate(cuts) if x in c)for x in M if cap[x]==(1,10)]
    need(len(opts)==36 and all(a|b|c|d!=(1<<36)-1 for a,b,c,d in it.combinations(opts,4)),'four-report cut')
    # The nine groups are the connected components of the projected 3-uniform hypergraph.
    dark={x for x in M if cap[x][0]==0}
    triples={c&dark for c in cuts}
    need(len(triples)==36 and set(map(len,triples))=={3},'projected cuts')
    parts={frozenset().union(*(c for c in triples if x in c))for x in dark if cap[x][1]>0}
    need(len(parts)==9 and len(set.union(set(),*parts))==36 and all(len(b)==4 for b in parts),'four-blocks')
    need(triples=={frozenset(a)for b in parts for a in it.combinations(b,3)},'complete triples')
    print('PASS 58,905 four-report tests and all 36 projected triples in nine blocks')
def upper(case):
    a=case['second'];d=case['scale']
    require(a in (1,3,4) and type(d) is int and d>0)
    terms=observable(a,case['terms'])
    for v in range(512):
        if v&(1|(1<<a)):continue
        y=combine([(d,target(a,v)),(-4,signal(terms,v))])
        for s in (1,-1):psd(combine([(32*d,I),(s,y)]))
    return frozenset(x for m,h,p,x in terms if h)
def maxterms(L):
    return tuple(sorted(t for t in L if not any(sub(t,v)and t!=v for v in L)))
def mins(L):
    out=[]
    for a in sorted(set(L),key=lambda v:(v.bit_count(),v)):
        if not any(sub(b,a) for b in out):out.append(a)
    return out
def poolcuts(options):
    # Bit t refers to an entire report with mask t. For each estimator,
    # loss of any one required term destroys that particular readout.
    up={s:sum(1<<m for m in M if sub(s,m))for s in range(512)}
    blocked=[0]
    for opt in sorted(options,key=lambda v:(len(v),v)):
        fails=mins(up[x]for x in opt)
        blocked=mins(a|b for a in blocked for b in fails)
    return blocked
def price(q):
    if q<=6:return 3*q
    if q<=9:return 5*q-10
    if q<=20:return 9*q-48
    return {21:159,22:177}[q]
def certify(data,old):
    lower_count(lower(data['lower']))
    menus={int(n):v for n,v in data['menus'].items()}
    need(set(menus)==set(range(1,23)), 'threshold range')
    for n,sel in menus.items():
        need(len(sel)==len(set(sel))==price(n) and set(sel)<=set(M),'menu length')
        need(all(sum(sub(r,k)for k in sel)>=n for r in R),'static survival')
    # Canonical calls 0 -> 1 and 0 -> 4. Exact L pullback when the two endpoints lie in one row.
    opts={1:{maxterms({r|3 if r&3 else r for r in R})},4:set()}
    cases=old['upper']+data['upper']
    for case in cases:
        sup0=upper(case)
        for p,perm in actions:
            if p[0]==0 and p[case['second']] in opts:
                opts[p[case['second']]].add(maxterms({perm[x] for x in sup0}))
    print('PASS',len(cases),'integer upper witnesses and lower envelope,',count,'nonempty principal minors')
    allpairs=set()
    for a in [1,4]:
        blocked=poolcuts(opts[a])
        print('representative 0 ->',a, 'distinct requirement sets',len(opts[a]),'minimal failure sets',len(blocked))
        for p,perm in actions:
            allpairs.add((p[0],p[a]))
            for n,u in menus.items():
                buy=sum(1<<k for k in u)
                # inverse placement of a purchase into the reference frame
                mask=sum(1<<m for m in M if buy&(1<<perm[m]))
                need(all((mask&x).bit_count()>=n for x in blocked),'insufficient survivors')
    need(allpairs==set(it.permutations(range(9),2)),'ports')
    print('PASS all 22 budgets, identity and 72 ordered calls. Prices')
    print(' '.join(str(price(n))for n in range(1,23)))
if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else D/'thresholds.json'
    cert=json.loads(path.read_text())
    old=json.loads((D.parent/'inputs/NIGHTFALL_Future_Observation_Audit/cert.json').read_text())
    certify(cert,old)

