"""Independent elementary finite identities, not an asymptotic RH proof."""
from fractions import Fraction as Q
from math import isqrt
def mobius(n):
    if n==1:return 1
    v=1
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            n//=p;v=-v
            if n%p==0:return 0
    if n>1:v=-v
    return v

def mul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def vec(A,b):return [sum(a*x for a,x in zip(row,b)) for row in A]
def T(A):return list(map(list,zip(*A)))
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def mats(n):
    A=[[j//i for j in range(1,n+1)] for i in range(1,n+1)]
    D=[[int(j%i==0) for j in range(1,n+1)] for i in range(1,n+1)]
    H=[[int(i<=j) for j in range(1,n+1)] for i in range(1,n+1)]
    M=[[mobius(j//i) if j%i==0 else 0 for j in range(1,n+1)] for i in range(1,n+1)]
    E=[[int(i==j)-int(j==i+1) for j in range(1,n+1)] for i in range(1,n+1)]
    return A,D,H,M,E
cnt=0
for n in range(1,65):
    A,D,H,M,E=mats(n)
    assert mul(D,H)==A
    assert mul(D,M)==eye(n)==mul(M,D)
    assert mul(H,E)==eye(n)==mul(E,H)
    inv=mul(E,M)
    assert mul(A,inv)==eye(n)==mul(inv,A)
    w=list(range(n,0,-1));z=vec(inv,w)
    assert vec(A,z)==w
    cnt+=n*n
# Exact random-row transition and iterated expectation.
tests=0
for n in range(1,11):
    A,*_=mats(n);B=mul(A,T(A));S=sum(B[i][i] for i in range(n));h=Q(1,2*n**3)
    alpha=h*S
    assert 0<alpha<1
    p=[Q(B[i][i],S) for i in range(n)]
    def gd(r):return [x-h*y for x,y in zip(r,vec(B,r))]
    def kz(r,i):
        return [r[j]-alpha*Q(B[j][i],B[i][i])*r[i] for j in range(n)]
    def mean(rows):
        return [sum(p[i]*rows[i][j] for i in range(n)) for j in range(n)]
    for r in ([Q(x) for x in range(n,0,-1)],
              [Q((-1)**i*(i+1),i+2) for i in range(n)],
              [Q(i*i-n) for i in range(n)]):
        assert mean([kz(r,i) for i in range(n)])==gd(r);tests+=1
        mean2=[sum(p[i]*p[j]*kz(kz(r,i),j)[k] for i in range(n) for j in range(n)) for k in range(n)]
        assert mean2==gd(gd(r));tests+=1
print(f"Verified {cnt} matrix entry positions over N=1..64 for exact factorizations and inverses.")
print(f"Verified {tests} exact one- and two-step expectation identities over N=1..10.")
print("No asymptotic or zeta zero theorem tested.")
