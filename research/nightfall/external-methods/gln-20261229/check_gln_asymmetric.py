from fractions import Fraction as Q
from math import factorial, comb
from random import Random

# Rational constants and central binomial recurrence, independent of floating point.
assert Q(314,100)**2/4*Q(1023,1024)*Q(256,289)>Q(109,50)
for x,y in [(Q(694,1000),2),(Q(848,1000),Q(7,3))]:
    assert sum(x**k/factorial(k) for k in range(8))>y
assert (Q(109,50)-Q(15,7))*2+5-Q(694,1000)-5*Q(848,1000)>0
for n in range(1,1001):
    assert 4*n*comb(2*n,n)**2>=16**n
for k in range(200,2501):
    m=Q(k,100); e=1/(m**4+1)
    assert m**4*e<1 and m*m*(m*m/2+e)<m**4
    assert (Q(109,50)-Q(15,7))*m+5-Q(694,1000)-5*Q(848,1000)>0

# A genuine near-span generator outside the real span: normal (m^(d-1),...,1).
# For each m at least six, v=z-error is in the hyperplane, error constant 1/sum(normal).
# Construct a dictionary on the first factor, then a bounded annihilating tensor.
# The resulting integer column is nonzero and annihilates that first dictionary.
rng=Random(20261229); tested=0; nontrivial=0
for m in range(6,16):
    d=m; n=[m**(d-1-i) for i in range(d)]; e=Q(1,m**4+1)
    z=[0]*(d-1)+[1]; v=[Q(a)-Q(1,sum(n)) for a in z]
    assert sum(a*b for a,b in zip(n,z))==1
    assert sum(a*b for a,b in zip(n,v))==0
    assert max(abs(a-b) for a,b in zip(z,v))<=e
    G=[[int(j==i)-m*int(j==i+1) for j in range(d)] for i in range(d-1)]
    assert all(sum(a*b for a,b in zip(n,g))==0 for g in G)
    for _ in range(100):
        # F lies in the hyperplane orthogonal to a=(1,-1,0,...).
        a=[1,-1]+[0]*(d-2); b=[rng.randint(-m,m) for _ in range(d)]
        F=[]
        for j in range(d-1):
            f=[rng.randint(-m,m) for _ in range(d)]; f[1]=f[0]; F.append(f)
        L=[[ai*bj for bj in b] for ai in a]
        assert max(abs(q) for row in L for q in row)<=m
        def mv(x): return [sum(ai*xi for ai,xi in zip(row,x)) for row in L]
        def dot(x,y): return sum(xi*yi for xi,yi in zip(x,y))
        assert all(dot(f,mv(g))==0 for g in G for f in F)
        col=mv(z); assert all(dot(f,col)==0 for f in F)
        assert max(map(abs,col))<m**4
        T=[sum(f[j]*rng.randrange(1,2) for f in F) for j in range(d)]
        assert dot(T,col)==0
        tested+=1; nontrivial+=any(col)
print('1000 exact central-coefficient checks; 2301 rational parameter controls;')
print(f'{tested} genuine off-span lattice/tensor instances, {nontrivial} nonzero contracted functionals; PASS')
