from fractions import Fraction as Q
from itertools import product
from math import prod
import random

def df(n): return prod(range(n,0,-2))
def moment(e):
    if any(v%2 for v in e): return Q(0)
    return Q(prod(df(v-1) for v in e),df(sum(e)+1))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
z=(0,0,0); E=[tuple(int(i==j) for i in range(3)) for j in range(3)]
def angular(s):
    a,b,c,d,e,f,g,h,i,j=s
    F={z:Q(a),E[0]:2*b,E[1]:2*c,E[2]:2*d,(2,0,0):e,(0,2,0):f,(0,0,2):g,(1,1,0):2*h,(1,0,1):2*i,(0,1,1):2*j}
    def M(p):return sum(v*moment(add(k,p)) for k,v in F.items())
    A=M(z); B=[Q(3,2)*M(x) for x in E]; C=[[Q(15,2)*(M(add(x,y))-(A/3 if k==l else 0)) for l,y in enumerate(E)] for k,x in enumerate(E)]
    t=Q(e+f+g,3)
    assert A==a+t and B==[b,c,d]
    assert C==[[e-t,h,i],[h,f-t,j],[i,j,g-t]]
    return A,B,C
rng=random.Random(20261126)
for _ in range(1000):
    s=[Q(rng.randrange(-20,21),rng.randrange(1,10)) for _ in range(10)]
    v=Q(rng.randrange(-20,21),7)
    shifted=[x+y*v for x,y in zip(s,[-1,0,0,0,1,1,1,0,0,0])]
    assert angular(s)==angular(shifted)
w=[-Q(13,24),Q(2,3),-Q(1,8)]; v=[Q(1,24),-Q(1,15),Q(1,40)]; x=[1,4,9]
assert [sum(a*b**k for a,b in zip(w,x)) for k in range(3)]==[0,1,0]
assert [sum(a*b**k for a,b in zip(v,x)) for k in range(3)]==[0,0,1]
assert sum(map(abs,w))==Q(4,3) and sum(map(abs,v))==Q(2,15)
for a,b,c in product(range(-4,5),repeat=3):
    y=[a+b*t+c*t*t for t in x]
    assert sum(i*j for i,j in zip(w,y))==b and sum(i*j for i,j in zip(v,y))==c
# Independent direct discrete autocorrelation; two anchored three-level laws.
p=[3,19,28]; q=[12,31,7]
def ac(a): return [sum(a[i]*a[i+k] for i in range(len(a)-k)) for k in range(len(a))]
assert ac(p)==ac(q) and p!=q[::-1]
assert sum(i*a for i,a in enumerate(p))==75 and sum(i*a for i,a in enumerate(q))==45
# Constant optical tidal matrices: formal Jacobi determinant to order lambda^4 after dividing by lambda^2.
for a,b in product(range(-8,9),repeat=2):
    tr=a+b; tr2=a*a+b*b; det=a*b
    assert Q(tr2,120)+Q(det,36)==Q(tr*tr,72)-Q(tr2,180)
    if b==-a: assert Q(tr2,120)+Q(det,36)==-Q(tr2,180)
print('PASS: 1000 rational angular tensors + gauge shifts, 729 scale triples, anchored homometry, 289 tidal determinant coefficients')
# Cross-sector transition tomography: edge differences give exactly the
# componentwise-zero-sum linear functionals. Exhaust all undirected 4-node graphs.
from itertools import combinations
edges=list(combinations(range(4),2))
for mask in range(64):
    E0=[e for t,e in enumerate(edges) if mask>>t&1]
    components=[]; unseen=set(range(4))
    while unseen:
        c={min(unseen)}
        while True:
            d=c|{j for i,j in E0 if i in c}|{i for i,j in E0 if j in c}
            if c==d: break
            c=d
        components.append(c); unseen-=c
    # Compare direct graph reachability with full ternary potential kernel enumeration.
    for p0 in product(range(-1,2),repeat=4):
        assert all(p0[i]==p0[j] for i,j in E0)==all(len({p0[i] for i in c})==1 for c in components)
    for target in product(range(-1,2),repeat=4):
        assert all(sum(target[i] for i in c)==0 for c in components)==all(sum(a*b for a,b in zip(target,p0))==0 for p0 in product(range(-1,2),repeat=4) if all(p0[i]==p0[j] for i,j in E0))
print('PASS: 64 four-node transition graphs, 5184 potential checks and 5184 target kernel checks')
