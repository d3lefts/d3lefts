"""Exact finite checks for GLN bridge. Not a Lean replay."""
from fractions import Fraction as Q
from itertools import product,combinations
from random import Random
from math import factorial, floor

rng=Random(20261229)
counts={}
def count(key,n=1): counts[key]=counts.get(key,0)+n
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def in_zonotope_dual(B,y,e):
    # All facet normals for a full-dimensional planar zonotope.
    return all(abs(det(b,y)) <= e*sum(abs(det(b,c)) for c in B) for b in B)
def in_zonotope_primal(B,y,e):
    # B=(e1,e2,u,v). Feasible region in the residual two variables.
    u,v=B[2:]
    rows=[(1,0,e),(-1,0,e),(0,1,e),(0,-1,e),
          (u[0],v[0],y[0]+e),(-u[0],-v[0],e-y[0]),
          (u[1],v[1],y[1]+e),(-u[1],-v[1],e-y[1])]
    for (a,b,c),(d,f,g) in combinations(rows,2):
        den=a*f-b*d
        if den:
            s,t=Q(c*f-b*g,den),Q(a*g-c*d,den)
            if all(i*s+j*t<=k for i,j,k in rows): return True
    return False
def rank2(vectors):
    u=next((v for v in vectors if v!=(0,0)),None)
    if u is None:return 0
    return 2 if any(det(u,v) for v in vectors) else 1

# Integral quotient lattice with explicitly surjective presentation.
for _ in range(75):
    B=[(1,0),(0,1),tuple(rng.randint(-4,4) for i in range(2)),tuple(rng.randint(-4,4) for i in range(2))]
    oldrank=0
    for e in [Q(0),Q(1,12),Q(1,8),Q(1,6),Q(1,4),Q(1,3),Q(1,2),Q(1)]:
        bounds=[floor(e*sum(abs(b[i]) for b in B)) for i in range(2)]
        accepted=[]
        for y in product(*(range(-q,q+1) for q in bounds)):
            a=in_zonotope_dual(B,y,e)
            assert a==in_zonotope_primal(B,y,e)
            count("lattice zonotope primal/dual")
            if a: accepted.append(y)
        r=rank2(accepted)
        assert r>=oldrank
        oldrank=r
        count("rank filtration")
    assert oldrank==2 # standard unit columns enter at e=1.

# Centered tensor errors: rational approximants and integer witnesses obtained
# from nearest-integer coefficients, including originals.
for _ in range(2000):
    m=rng.randint(2,9)
    f=[[rng.randint(-m,m) for i in range(3)] for j in range(m)]
    g=[[rng.randint(-m,m) for i in range(3)] for j in range(m)]
    e=Q(1,m**5+1)
    # Work with integral exact generators and with near integer combinations
    # constructed by choosing rational coefficients whose perturbations fit e.
    def generator(F):
        c=[Q(rng.randint(-4,4))+Q(rng.randint(-1,1),2*m*m*(m**5+1)) for _ in F]
        u=[sum(cj*v[i] for cj,v in zip(c,F)) for i in range(3)]
        z=[floor(x+Q(1,2)) for x in u]
        assert max(abs(a-b) for a,b in zip(u,z))<=e/2
        if rng.randrange(3)==0:
            z=F[0][:]; u=list(map(Q,z))
        else:
            q=[floor(t+Q(1,2)) for t in c]
            u=[a-sum(qj*v[i] for qj,v in zip(q,F)) for i,a in enumerate(u)]
            z=[a-sum(qj*v[i] for qj,v in zip(q,F)) for i,a in enumerate(z)]
        assert max(map(abs,u))<=Q(m*m,2)
        assert max(abs(a-b) for a,b in zip(u,z))<=e
        return z,u
    z,u=generator(f); w,v=generator(g)
    assert max(abs(a*b-c*d) for a,c in zip(z,u) for b,d in zip(w,v))<=m*m*e+e*e
    count("centered tensor witness")
    count("centered tensor coordinate",9)

# Exact rational inequalities in the stated m^47/m^15 bounds; analytic
# uniform proof separately in README.
assert 99**7<2**47
assert Q(99,100)*Q(32,33)**2>Q(9,10)
assert sum(Q(7,10)**k/factorial(k) for k in range(5))>2
assert sum(Q(11,10)**k/factorial(k) for k in range(7))>3
for q in range(1,80):
    for p in range(2*q,5*q+1):
        m=Q(p,q); M=m**5+1; e=1/M; n=floor(m**15)
        assert (3*M)**7<=m**47
        assert m**3*(m*m*e+e*e)<1
        assert n>=Q(99,100)*m**15 and n<=m**15
        assert n/M**2>Q(9,10)*m**5
        assert Q(9,10)*m**4>Q(11,10)+15*(Q(7,10)+(m-2)/2)
        count("rational exponent inequalities")
import json
print(json.dumps(counts,sort_keys=True,indent=2))
print("Total",sum(counts.values()),"exact checks (counts by category; not a full proof replay)")
