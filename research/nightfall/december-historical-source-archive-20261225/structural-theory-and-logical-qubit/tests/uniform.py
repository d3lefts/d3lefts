"""Exact local operators and negative controls for the uniform estimate."""
from itertools import product, combinations
from fractions import Fraction as Q
from pathlib import Path
from math import prod
import re

src = (Path(__file__).resolve().parents[1]/'src/uniform.tex').read_text()
flips = re.findall(r'^\$[DE]\$ & (\d+) & \$([\d,]+)\$',src,re.M)
bases = re.findall(r'^\$[DE]\$ & \$([\d,]+)\$ & \$([\d,]+)\$',src,re.M)[2:]
assert len(flips)==len(bases)==2
def sign(x):
    a,b,c,d,e,q,t = ((x>>j)&1 for j in range(7))
    return (-1)**((b*q*(d^t)^b*(a^d)*(a^e)^c*q*(a^e^q)^a*t^c*q^q*t)&1)
V=[sign(x^17) for x in range(64)]
T=[sign(x+64) for x in range(64)]
P=[a*b for a,b in zip(V,T)]
assert sum(P)==0
def dot(x,y):
    return (x&y).bit_count()%2
def rank(columns):
    image={tuple(dot(x,y) for y in columns) for x in range(64)}
    return len(image).bit_length()-1
def integers(s):
    return list(map(int,s.split(',')))
def apply(y,s):
    return [y[x^s]*V[x]*V[x^s] for x in range(64)]

for i,C in enumerate([[4,10,24,34,34,34,50,67,77,80,86,91,92,104,109,124,127,64],
        [127,126,120,109,104,94,92,91,87,86,77,71,67,64,64,64,36,34,34,26,24,4]]):
    s=int(flips[i][0])
    J=integers(flips[i][1])
    assert J==[y for y in C if dot(y,s)]
    assert len(J)==rank(J)==6
    assert all(rank(J[:k]+J[k+1:])<6 for k in range(6))
    assert apply(V,s)==V and apply(T,s)==[-t for t in T]
    bad=T.copy()
    bad[0]*=-1
    assert apply(bad,s)!=[-t for t in bad]
    basis,costs=map(integers,bases[i])
    assert len(basis)==rank(basis)==6
    for index,(g,cost) in enumerate(zip(basis,costs,strict=True)):
        J=[y for y in C if dot(y,g)]
        assert cost==1+len(J)+6-rank(J)
        R=J.copy()
        for y in C:
            if rank(R+[y])>rank(R):
                R.append(y)
        assert len(R)+1==cost and rank(R)==6
        if not i and index<3:
            assert all(P[x]==P[x^g] for x in range(64))
        # Test both parities of the remaining signs and both directions
        # of each physical permutation, at phase (3+4i)/5.
        for label,h in product([0,1],[1,-1]):
            def amp(x):
                return (5*sign(x),0) if not label else (3*V[x],4*h*T[x])
            def ratio(x):
                v,w=amp(x)
                r,t=amp(x^g)
                return (v*r+w*t,v*t-w*r)
            for x in range(64):
                a,b=ratio(x)
                assert a*a+b*b==625 and ratio(x^g)==(a,-b)
                if label:
                    assert (a,b)==(V[x]*V[x^g]*(9+16*P[x]*P[x^g]),
                                   V[x]*V[x^g]*12*h*(P[x^g]-P[x]))
    start=1 if i else 2
    charges=[]
    for m in range(start,4097):
        b=9*m if i else 5*m+1
        assert 4*m+3<=b
        if m<(3 if i else 4):
            for k,d in enumerate(costs):
                assert d+(4*(m-1) if i or k>=3 else 0)<=b
            n=22*m if i else 17*m+1
            price=6*m+(n-6*m-2)//(b//4)+1
            charges.append(price)
            assert price<=27
            continue
        w=(b-1)//(22 if i else 17)
        c=(m-1)//w+1
        if not i and m==4:
            tests=4+2
            assert 1+6*3<=b and w==1
        elif not i and m in (5,6):
            tests=m
            assert 24<=b
        else:
            tests=c+1
            assert c<=(4 if i else 5) and 1+6*c<=b
        assert tests<=6
    assert charges==([14,20] if i else [23,27])
    print("column count, reflection, basis costs, small-case tests, last m",
          len(C),s,costs,charges,m)

# Verify the consistency tests on both constant and mixed branch strings.
cases=0
for i in [0,1]:
    for m in range(3 if i else 4,13):
        w=(9*m-1)//22 if i else 5*m//17
        parts=[range(k,min(k+w,m)) for k in range(0,m,w)]
        for y in product([0,1],repeat=m):
            if not i and m in (5,6):
                accept=all(y[j]==y[(j+1)%m] for j in range(m))
            else:
                equal=all(len({y[j] for j in A})==1 for A in parts)
                if not i and m==4:
                    agree=y[0]==y[1]==y[2] and y[1]==y[2]==y[3]
                else:
                    agree=len({y[A[0]] for A in parts})==1
                accept=equal and agree
            assert accept==(len(set(y))==1)
            cases+=1
print("global branch strings through twelve blocks",cases)

# In the V,iT basis the last rotation is an ordinary real rotation.
for t in range(1,100):
    a=Q(10000-t*t,10000+t*t)
    h=Q(200*t,10000+t*t)
    R=((a*a-h*h,2*a*h),(2*a*h,h*h-a*a))
    for v,w in [((a,h),1),((-h,a),-1)]:
        assert [sum(x*y for x,y in zip(row,v)) for row in R]==[w*x for x in v]
print("rotation eigenvector checks",198)
# Let z=a^2. Test all principal minors of twice the competitor.
# The U,T entry is zero, so the two other off-diagonals enter as squares.
for j in range(1,1001):
    z=Q(j,1000)
    d,e=3*z,1-3*z
    u,v=z,z*(1-z)
    minors=[1,d,e,d-u,e,d*e-v,(d-u)*e-v]
    assert 1+d+e==2 and minors[-1]==z*(1-5*z)
    assert (min(minors)>=0)==(z<=Q(1,5))
    assert (d-z)/2==z and (e-(1-z))/2==-z
    if j==200:
        assert min(minors)==0
print("positive tests including equality, rejected continuations",200,800)
