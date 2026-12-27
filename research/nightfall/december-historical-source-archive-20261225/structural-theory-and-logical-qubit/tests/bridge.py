"""Rational phase construction and algebraic jump loci, tested in small dimensions."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from functools import cache
from collections import defaultdict

D = [4,10,24,34,34,34,50,67,77,80,86,91,92,104,109,124,127,64]
E = [127,126,120,109,104,94,92,91,87,86,77,71,67,64,64,64,36,34,34,26,24,4]
def f(x):
    a,b,c,d,e,q,t = ((x>>i)&1 for i in range(7))
    return (b*q*(d+t)+b*(a+d)*(a+e)+c*q*(a+e+q)+a*t+c*q+q*t)%2

def supports(C):
    words = [sum(((u&a).bit_count()&1)<<i for i,a in enumerate(C)) for u in range(128)]
    minimum = min(w.bit_count() for w in words[64:])
    assert minimum==(6 if C==D else 9)
    sets = [S for S in words[64:] if S.bit_count()==minimum]
    assert len(sets)==7
    for S in sets:
        one = {words[i]&~S:i for i in range(64,128)}
        assert len(one)==64
        fibres = defaultdict(list)
        for i in range(64):
            j = one[words[i]&~S]
            fibres[words[i]&S,words[j]&S].append((i,j))
        assert len(fibres)==len({i for i,j in fibres})==len({j for i,j in fibres})==32
        assert all(len(v)==2 for v in fibres.values())
        yield list(fibres.values())

physical = list(supports(D))+list(supports(E))
@cache
def local(F0,G0):
    den = F0*F0+G0*G0
    assert F0>=0 and den>0
    A,B = F0*F0-G0*G0,2*F0*G0
    assert A*A+B*B==den*den
    phase = [(A,B) if f(i) else (den,0) for i in range(128)]
    # Compute actual cross operators on minimum supports, entry by entry.
    for fibres in physical:
        for pairs in fibres:
            r=s=0
            for i,j in pairs:
                a,b=phase[i]
                c,d=phase[j]
                r+=a*c+b*d
                s+=b*c-a*d
            assert r*r+s*s == 4*F0*F0*den**3
    return F(F0*F0,den)

def orders(inputs):
    q2 = [local(a,b) for a,b in inputs]
    w = [max(prod(v for j,v in enumerate(q2) if j not in S)
             for S in combinations(range(len(inputs)), k)) for k in range(len(inputs)+1)]
    return next(i for i,t in enumerate(w) if t>0),w.index(1)

def grid_bad(h):
    # Scalar quadratic witness from one nonnegative defining polynomial.
    return len({t*t+(1+h)*t for t in (-1,0,1)})<3

# All 6^3 compatible assignments to three rational points on m=2 blocks.
assignments = 0
pairs = [(a,b) for a in range(3) for b in range(a,3)]
for values in product(pairs,repeat=3):
    table=dict(zip([-1,0,1],values))
    for z in range(-2,3):
        inp=[]
        J,L=table.get(z,(0,2))
        for s in [1,2]:
            A=prod((z-w)**2 for w,(j,l) in table.items() if j>=s)
            B=prod((z-w)**2 for w,(j,l) in table.items() if l<s)
            assert grid_bad(A)==(J>=s) and grid_bad(B)==(L<s)
            inp.append((A,B))
        assert orders(inp)==(J,L)
        assignments+=1
print("paired orders, including exterior probes",assignments)

# Two private blocks with two entries. Evaluate the actual selector polynomials.
def selector(x,m):
    nodes = [x**(1+2*h) for h in range(2*m)]
    ds = [prod(y-t for t in nodes if t!=y) for y in nodes]
    D = prod(ds)
    assert D!=0
    for k,y in enumerate(nodes):
        e = [prod(y-t for i,t in enumerate(nodes) if i!=j)*
             prod(d for i,d in enumerate(ds) if i!=j) for j in range(2*m)]
        assert e==[D*(j==k) for j in range(2*m)]
        G=prod(y-t for t in nodes)
        tag=sum((1+j//2)*v for j,v in enumerate(e))
        yield (x,G,y*G,tag),e[1::2]

slots={(x,m):list(selector(x,m)) for x in (2,3) for m in (2,4)}
compare=accidental=0
for z in product(range(-2,3),repeat=4):
    a,b,c,d=z
    loss=min(int(a!=0)+int(b!=0),int(c!=0)+int(d!=0))
    g=[(a*a+b*b)*(c*c+d*d),(a*b*c*d)**2]
    assert orders([(1,t) for t in g])==(0,loss)
    for u,clauses in [(0,[z[:2],z[2:]]),(1,[(t,) for t in z])]:
        flags=[]
        for x in [2,3]:
            p=[sum(v*x**i for i,v in enumerate(row)) for row in clauses]
            out=[pub+(sum(r*s for r,s in zip(p,e)),) for pub,e in slots[x,len(p)]]
            flags.append(set())
            for i,j in combinations(range(len(out)),2):
                eq=out[i]==out[j]
                compare+=1
                assert eq==(i//2==j//2 and p[i//2]==0)
                if eq:
                    flags[-1].add(i//2)
        assert bool(flags[0]&flags[1])==(loss<=u)==grid_bad(g[u])
        accidental+=bool(flags[0]) and not (loss<=u)
assert accidental>0
print("priced vectors, node comparisons, false positives if only X=2",625,compare,accidental)
print("local phases, retained supports per phase, entries",local.cache_info().currsize,
      len(physical),local.cache_info().currsize*len(physical)*32)
# Accidental collisions and rational witnesses separating h from h+2.
for h in range(1,101):
    z=2**h
    assert len({t*(t-z) for t in (-1,0,1)})==3
    assert 2**h*(2**h-z)==0
    lo,hi=F(1),F(2)
    for _ in range(32):
        r=(lo+hi)/2
        if 3*r**h>4:
            hi=r
        elif 3*r**(h+2)<=4:
            lo=r
        else:
            break
    assert 3*r**h<4<3*r**(h+2)
    assert local(1,1)==F(1,2)
print("nonuniformity witnesses, accidental exponents",100,100)
