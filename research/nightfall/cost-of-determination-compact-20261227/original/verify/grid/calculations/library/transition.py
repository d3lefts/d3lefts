"""Separate exact finite checks of the single-family theorem. Standard library only."""
from itertools import combinations,product,permutations
from collections import Counter
from fractions import Fraction as Q
from math import prod
import json,csv
from pathlib import Path
if not __debug__:raise RuntimeError('Run without -O')
out=Path(__file__).parent/'tables'
out.mkdir(exist_ok=True)
lines=[[7,56,448],[73,146,292]]
R=[511^(a|b) for a in lines[0] for b in lines[1]]
B=[511^sum(1<<(3*i+j) for i,j in enumerate(p)) for p in permutations(range(3))]
masks=[i for i in range(512) if not any((i&b)==b for b in B)]
def char(z,m):return (-1)**((z&m).bit_count())
def t6(z):return sum(char(z,b) for b in B)
def l18(z):return 1+sum(char(z,r) for r in R)
def active(z,i,j):return any((r&lines[i][j])==0 and char(z,r)<0 for r in R)
states={}
for i in (0,1):
    cnt=Counter()
    for z in range(512):
        f=tuple(int(active(z,i,j)) for j in range(3))
        cnt[t6(z),l18(z),sum(f)]+=1
        states[f]=(Q(t6(z),6),Q(l18(z),18))
    assert cnt==Counter({(6,10,0):32,(-2,2,2):288,(2,-2,3):192})
assert len(states)==5
print('PASS direct 512-sign table, both orientations, 5 possible flags')
def hist(zs,m):return Counter(x&m for x in zs)
def zero_marginal(K,m):
    vals=Counter()
    for x,a in enumerate(K): vals[x&m]+=a
    return all(a==0 for a in vals.values())
def expect(g,F):
    return Q(sum(v*F(x) for x,v in enumerate(g)),sum(map(abs,g)))
D=[t6(x) for x in range(512)]
assert all(zero_marginal(D,m) for m in masks)
assert (expect(D,l18)/18,expect(D,t6)/6)==(0,Q(4,9))
for r in R:
    K=[a+char(x,r) for x,a in enumerate(D)]
    assert (expect(K,l18)/18,expect(K,t6)/6)==(Q(4,153),Q(8,17))
    for m in masks: assert zero_marginal(K,m)==(m&r!=r)
print('PASS 4/9 floor and all nine strict rectangle cuts')
# All possible optimum triples are the parallel triples. Derive them from all useful sets.
hits={m:frozenset(r for r in R if r&m==r) for m in masks}
assert max(map(len,hits.values()))==3
trips={tuple(sorted(T)) for T in combinations([k for k,v in hits.items() if len(v)==3],3) if len(set().union(*(hits[m] for m in T)))==9}
canonical=set()
for i in [0,1]:
    rows=lines[i]
    for T in product(*[[m for m in masks if m&(511^row)==(511^row)] for row in rows]):
        canonical.add(tuple(sorted(T)))
assert trips==canonical and len(trips)==128
# Check one local marginal for each possible strip with each possible extra cell and flag.
A=[(a*7)^(b*73) for a in (0,1,8,9,64,65,72,73) for b in range(8)]
assert len(A)==64 and all((t6(z),l18(z))==(6,10) for z in A)
cases=0
for i in [0,1]:
    for j,row in enumerate(lines[i]):
        for M in [m for m in masks if m&(511^row)==(511^row)]:
            quiet=hist(A*3,M);act=None
            for e,zrow in enumerate(lines[i]):
                flip=[x^(1<<a) for x in A for a in range(9) if zrow>>a&1]
                assert all((t6(z),l18(z))==(-2,2) for z in flip)
                F=hist(flip,M)
                if e==j:assert F==quiet
                else:
                    assert F!=quiet
                    if act==None:act=F
                    else:assert act==F
                cases+=1
assert cases==72
print('PASS all 128 triples classified and 72 actual sign-marginal laws, including every extra cell')
# Direct joint distributions. Use integer masses with a common denominator, every pair of
# ordered strip shapes, orientation, inactive index and extra cells. The two mixtures
# reduce to a common convex combination of the four product conditional laws.
for j in range(3):
    pair=lambda v,w:(int(v!=j and v!=-1),int(w!=j and w!=-1))
    plus=Counter([pair(-1,-1)]*3+[pair(u,v) for u in range(3) for v in range(3) if u!=v])
    minus=Counter([pair(u,u) for u in range(3)]+[pair(u,-1) for u in range(3)]+[pair(-1,u) for u in range(3)])
    assert plus==minus==Counter({(0,0):3,(1,1):2,(1,0):2,(0,1):2})
# The gap in the unscaled observation, checked directly at endpoints.
def pairvalue(i,j,x):
    a,b=[(Q(5,9),Q(1,9))[h] for h in [i,j]]
    c,d=[(Q(1),Q(-1,3))[h] for h in [i,j]]
    return (1-x)*Q(9,5)*a*b+x*c*d
def gap(x):
    F=lambda i,j:pairvalue(i,j,x)
    return (F(0,0)+F(1,1)-2*F(1,0))/3
for x in [Q(0),Q(1),Q(2,7)]:
    assert gap(x)==Q(16,135)*(1+4*x)
assert gap(Q(2,7))==Q(8,9)*Q(2,7)
assert (gap(Q(0))/(Q(8,9)-gap(Q(1))+gap(Q(0))))==Q(2,7)
print('PASS same conditional distributions and exact affine crossing at 2/7')
def estimate(M):
    return (5-2*sum(t>0 for t in M)+Q(2,7)*sum(t==2 for t in M))/9
# Enumerate all flag words, not just aggregate types.
for k in range(1,7):
    bounds=[Q(0),Q(0)]
    for fs in product(states,repeat=k):
        T=prod(states[f][0] for f in fs)
        S=Q(9,5)**(k-1)*prod(states[f][1] for f in fs)
        g=estimate(tuple(map(sum,zip(*fs))))
        for i,x in enumerate((Q(2,7),Q(1))):
            bounds[i]=max(bounds[i],abs((1-x)*S+x*T-g))
    assert bounds==[Q(8,63),Q(4,9)]
    print('PASS k =',k,'flag words',len(states)**k,'maximum errors',*bounds)
# Derive the full two-grid table of labels for the robust interpolation regime.
layers=[]
groups=[]
for orient in lines:
    for add in [-1,0,1,2]:
        groups.append([(511^r)|(0 if add<0 else [1<<i for i in range(9) if r>>i&1][add]) for r in orient])
for a,b in product(groups,repeat=2):
    for t in range(3):
        layer=[(a[j],b[(j+t)%3]) for j in range(3)]
        assert all(tuple(sorted(row)) in trips for row in zip(*layer))
        layers.append(layer)
flat=[p for row in layers for p in row]
assert len(layers)==192 and len(flat)==len(set(flat))==576
U=flat[:195];C=list(product(sum(groups[:3],[]),sum(groups,[])))
assert len(U)==195 and len(C)==216 and set(flat[:216])==set(C)
def coverage(A):
    return min(sum(r in hits[m[j]] for m in A) for j in range(2) for r in R)
assert coverage(U)==65 and coverage(C)==72
def maximum(a):return min(22,a//3,(a+48)//9)
assert min((a*b,a,b) for a in range(1,217) for b in range(1,217) if min(b*maximum(a),a*maximum(b))>=65)==(216,9,24)
# Only complete triples are used for this witness. The surviving median handles substitutions.
(out/'original_65.json').write_text(json.dumps(dict(q=65,format='low bit = upper left, then row order. Each layer is a triple.',unrestricted_layers=layers[:65],cartesian_layers=layers[:72]),sort_keys=True)+'\n')
print('PASS 192 disjoint two-grid layers, verified 195-label and 216-label menus at q=65')

