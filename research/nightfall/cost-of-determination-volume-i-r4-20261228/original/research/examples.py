"""Direct checks of the opening, closing and related finite examples."""
from math import comb,gcd,factorial
from fractions import Fraction as F
from itertools import combinations,product,permutations
from collections import Counter
if not __debug__:raise SystemExit('Run without -O')
def powerset(A):
    for n in range(len(A)+1):
        yield from map(frozenset,combinations(A,n))
def hit(S,rows,q):
    return all(len(S&R)>=q for R in rows)
def prices(U,rows,p,q):
    plans=list(powerset(U))
    f={S for S in plans if hit(S,rows,q)}
    costs={S:sum(p[i] for i in S) for S in plans}
    c=min(costs[S] for S in f)
    allbad=set(plans)-f
    cheap={S for S in plans if costs[S]<c}
    def cert(bad):
        return min(len(H) for H in powerset(rows) if not any(hit(S,H,q) for S in bad))
    return c,cert(cheap),cert(allbad)
U='ABCD';rows=list(map(frozenset,['AB','BC','CD']))
assert prices(U,rows,dict.fromkeys(U,1),1)==(2,2,3)
assert prices(U,rows,dict(zip(U,(1,4,4,1))),1)==(5,3,3)
coeff=dict(zip(U,[15,5,2,6]))
for S in powerset(U):
    for R,z in zip(rows,[2,3,5]):
        assert (gcd(*(coeff[x] for x in S))%z==0)==(not S&R)
    assert (gcd(*(coeff[x] for x in S))==1)==hit(S,rows,1)
print('Four-report price, weighted proofs, prime witnesses and all 16 decisions')
def received(x,er):
    return {r for r in product('01*',repeat=len(x)) if r.count('*')<=er and sum(a!=b and b!='*' for a,b in zip(x,r))<=1}
for t in (1,2):
    common=received('00000',t)&received('11110',t)
    assert bool(common)==(t==2)
    if t==2:assert tuple('**100') in common
def scores(d):return [(d+1-j)*(1-F(1,2**j)) for j in range(1,d+1)]
assert scores(3)==[F(3,2),F(3,2),F(7,8)]
assert scores(4)==[2,F(9,4),F(7,4),F(15,16)]
tops=[(set('2'),3),(set('1'),4),(set(),5)]
assert [min(c for m,c in tops if s.isdisjoint(m))for s in powerset('12')]==[3,3,4,5]
U='123456'
T=list(map(frozenset,combinations(U,3)))
families=[{s for s in powerset(U) if hit(s,T,q)} for q in (1,2,3)]
assert [min(map(len,group)) for group in families]==[4,5,6]
pairs=set(map(frozenset,combinations(U,2)))
edges=[set(map(frozenset,combinations(t,2))) for t in T]
assert not any(set.union(*c)==pairs for c in combinations(edges,5))
pick=list(map(frozenset,['123','124','345','346','561','562']))
assert {s for s in powerset(U) if hit(s,pick,2)}==families[1]
assert sum(not r&s for r,s in combinations(T,2))==10
print('Fault model, shared-label scores, discount table and six-label proof, including every five-triple menu')

def evaluate(pairs,U):
    return [r for r in pairs if r<=U]
sq=list(product(range(3),repeat=2))
forbid=[set(sq)-set(enumerate(p)) for p in permutations(range(3))]
rect=[frozenset((a,b) for a,b in sq if a!=i and b!=j)for i,j in sq]
eligible=[s for s in powerset(sq) if not evaluate(forbid,s)]
reports=[s for s in eligible if len(evaluate(rect,s))==3]
assert len(eligible)==478 and len(reports)==24
menus=[m for m in combinations(reports,3) if len(set.union(*(set(evaluate(rect,s))for s in m)))==9]
assert Counter(sum(len(s)==6 for s in m) for m in menus)=={0:54,1:54,2:18,3:2}
assert len(menus)**2==16384
assert [216981504+2187*r for r in (1003519,1003520)]==[2411677557,2411679744]
assert [3*q if q<=6 else 5*q-10 if q<=9 else 9*q-48 if q<=20 else {21:159,22:177}[q] for q in (6,7,9,10,20,21,22)]==[18,25,35,42,132,159,177]
for n in range(1,91):
    assert all(gcd(*t)==1 for t in combinations((6,10,15,n),3))==(gcd(n,30)==1)
assert (1+F(3,5))/2==F(4,5)
print('Grid catalogue, operation premium, coupled visibility and erasure repair')

states=list(product((0,1),repeat=3))
def loss(idx):
    groups={}
    for s in states:groups.setdefault(tuple(s[i] for i in idx),[]).append(s[1+s[0]])
    return sum(sum((v-F(sum(g),len(g)))**2 for v in g) for g in groups.values())/len(states)
assert loss([])==loss([0])==F(1,4) and loss([1])==F(3,16)
assert min(loss(c) for c in combinations(range(3),2))>0
assert [sum(k**2 for i,j,k in ((0,0,2),(0,1,3),(1,0,3),(1,1,1)) if i in s or j in s) for s in powerset((0,1))]==[0,22,19,23]
assert [sum(1-F(min(m,r),m) for m in (3,6)) for r in [2,3]]==[1,F(1,2)]
assert [min(sum(b if i in S else a for i,(a,b) in enumerate([(2,5),(3,2),(4,6)])) for S in powerset(range(3)) if 6-len(S)<=m) for m in (4,5)]==[10,8]
assert sum(x[0]<x[2] and x[1]<x[3] for x in permutations(range(4)))==6
assert 2**4<factorial(4)<=2**5
assert F(2,3)*F(3,4)==F(1,2) and F(3*3,2*2)*F(1,2)==F(9,8)
print('Conditional risk, variance coverage, strict thresholds, batch prices, comparisons and window example')
def readings(c,x,y,z):return ((y,-x),(y+z,-x-c))
assert readings(4,2,5,3)==((5,-2),(8,-6))
assert readings(2,4,-1,3)==((-1,-4),(2,-6))
assert comb(6,3)//2==10 and comb(comb(4,2)+1,2)-comb(4,4)==20
from sympy import symbols,expand,diff,simplify,sqrt
t,P,Y=symbols('t P Y',positive=True)
f=sqrt(P*P+Y)
assert simplify(2*diff(f,Y)*(P*diff(f,P)+2*Y*diff(f,Y)))==1
assert expand(diff(3+2*t*t+2*t**3/3,t)-(2+t)*diff(1+t*t,t))==0
assert expand((1-t)*t**4+t*(1-t)**2)==t-2*t*t+t**3+t**4-t**5
print('Calibrated data, dimensions, material derivatives and formal two-point state')
U=set(range(1,10)); A={1,2,3,4,5};B={1,2,6,7,8};C=U-{1,3,4};S=U-{8}
assert [len(s&S) for s in (A,C,B)]==[5,5,4]
assert S-{1,2,6,7}=={3,4,5,9} and not (S-{1,2,6,7})&B
assert min(len(t) for t in powerset(U) if hit(t,[A,C],5))==8
print('PASS finite examples, including closing purchase')

