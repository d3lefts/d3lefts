from fractions import Fraction as Q
from itertools import product
from random import Random

def mu(n):
    a=1; p=2
    while p*p<=n:
        if n%p==0:
            n//=p; a=-a
            if n%p==0: return 0
        p+=1
    return -a if n>1 else a

def forward(m):
    n=len(m)-1
    return [Q(0)]+[sum((Q(mu(k),k)*m[j*k] for k in range(1,n//j+1)),Q(0)) for j in range(1,n+1)]
def inverse(M):
    n=len(M)-1
    return [Q(0)]+[sum((M[j*k]/k for k in range(1,n//j+1)),Q(0)) for j in range(1,n+1)]
def decode(y):
    n=len(y)-1; m=[0]*(n+1)
    for j in range(n,0,-1):
        z=y[j]-sum((Q(mu(k),k)*m[j*k] for k in range(2,n//j+1)),Q(0))
        m[j]=(z+Q(1,2)).__floor__()
    return m
c=0
for n in range(1,9):
    for a in product(range(3),repeat=n):
        m=[0]+list(a); M=forward(m)
        assert inverse(M)==m
        for sign in [-1,1]:
            y=[Q(0)]+[M[j]+Q(499,1000)*(-1)**j*sign for j in range(1,n+1)]
            assert decode(y)==m
        c+=1
r=Random(20261230)
for n in [17,31,64,100,200]:
    for _ in range(100):
        m=[0]+[r.randrange(10000) for j in range(n)]
        M=forward(m); assert inverse(M)==m
        y=[Q(0)]+[M[j]+Q(r.randrange(-499,500),1000) for j in range(1,n+1)]
        assert decode(y)==m
        c+=1
impulses=0
for n in range(1,101):
    for k in range(1,n+1):
        m=[0]+[j if k%j==0 else 0 for j in range(1,n+1)]
        M=forward(m)
        assert M==[Q(0)]+[Q(k) if j==k else Q(0) for j in range(1,n+1)]
        assert m[1]==1; impulses+=1
# Independent exact finite linear midpoint ambiguity.
assert abs(Q(1,2)-0)==abs(Q(1,2)-1)==Q(1,2)
print(f'PASS: {c:,} forward/inverse and noisy decoding fixtures; {impulses:,} indispensable-probe witnesses; sharp midpoint.')
