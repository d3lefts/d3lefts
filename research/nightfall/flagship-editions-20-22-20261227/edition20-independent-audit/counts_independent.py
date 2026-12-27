"""Direct exact static and counting portion, independently generated masks."""
import itertools as it, collections
from fractions import Fraction as F
from pathlib import Path
import json
D=Path(__file__).parent/'source/NIGHTFALL_20'
j=json.loads((D/'check/thresholds.json').read_text())
S=set(range(9))
R=[frozenset(3*r+c for r in range(3) if r!=a for c in range(3)if c!=b)for a,b in it.product(range(3),repeat=2)]
T=[frozenset(S-{3*i+p[i] for i in range(3)})for p in it.permutations(range(3))]
Z=[frozenset(i for i in range(9)if v>>i&1)for v in range(512)]
M=[a for a in Z if not any(t<=a for t in T)]
def w(a,b):return 1-2*(len(a&b)%2)
Rs=[sum(w(x,a)for a in R)for x in Z]
Ts=[sum(w(x,a)for a in T)for x in Z]
assert set(zip(Rs,Ts))=={(9,6),(1,-2),(-3,2)} and all(abs(3*t-r-1)==8 for r,t in zip(Rs,Ts))
for r in [None]+R:
 K=[v+(0 if r is None else w(x,r))for v,x in zip(Ts,Z)]
 assert sum(K)==0 and F(sum(v*k for v,k in zip(Ts,K)),6*sum(abs(k)for k in K))==(F(4,9)if r is None else F(8,17))
cap={v:sum(a<=v for a in R)for v in M}
assert collections.Counter(cap.values())=={0:328,1:126,3:24}
assert all(sum(r<=v for v in M)==22 for r in R)
# Construct all 8 parallel triple families explicitly. Every rectangle covered once.
families=[]
for orientation in (0,1):
 strips=[frozenset(x for x in S if (x//3 if orientation==0 else x%3)!=a)for a in range(3)]
 extras=[sorted(S-s)for s in strips]
 for k in range(4):
    q=[s if k==0 else s|{extra[k-1]}for s,extra in zip(strips,extras)]
    assert all(v in M for v in q) and all(sum(r<=v for v in q)==1 for r in R)
    families+=q
assert len(set(families))==24
for q in range(1,23):
 sel=families[:3*min(q,8)]
 if q>8:
    for r in R:sel+=sorted([v for v in M if cap[v]==1 and r<=v],key=lambda x:sum(1<<i for i in x))[:q-8]
 assert len(sel)==len(set(sel))==max(3*q,9*q-48) and all(sum(r<=v for v in sel)>=q for r in R)
# Rebuild dynamic state support cuts from term list rather than stored CSV.
supports=[Z[m]|({0} if a else set())|({4} if b else set())for m,a,b,k in j['lower']['terms']if k]
pms=[]
for r,c in it.product(it.permutations(range(3)),repeat=2):
 for tr in [False,True]:pms.append(tuple(3*(c[y]if tr else r[x])+(r[x]if tr else c[y])for x,y in it.product(range(3),repeat=2)))
cuts={frozenset(v for v in M if any(frozenset(p[i]for i in s)<=v for s in supports))for p in pms}
maxima={v for v in M if len(v)==7};bare={v for v in M if cap[v]==3 and len(v)==6}
assert (len(maxima),len(bare),len(cuts))==(18,6,36)
assert all(len(x&maxima)==6 and not x&bare and sum(cap[v]>0 for v in x)==20 for x in cuts)
middle=[]
for q in (7,8,9):
 for a,b,k in it.product(range(19),range(7),range(5*q-10)):
    if a+b+k<5*q-10 and 3*(a+b)+k>=9*q and 12*a+10*k>=36*q:middle.append((q,a,b,k))
assert middle==[(7,18,2,4)]
upper=[(q,len(j['menus'][str(q)]))for q in range(1,23)]
assert [(q,p-max(3*q,9*q-48))for q,p in upper if p>max(3*q,9*q-48)]==[(7,4),(8,6),(9,2),(21,18),(22,27)]
print('PASS all 512 sign vectors, 10 static half-gaps, 22 constructed static optimal menus, 36 intervention cut identities, middle tuple',middle)
print('PASS positive bands',[(q,p-max(3*q,9*q-48))for q,p in upper if p>max(3*q,9*q-48)])
