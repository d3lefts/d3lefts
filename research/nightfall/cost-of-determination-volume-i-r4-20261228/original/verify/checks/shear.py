"""Jacobi signs and order for independent noncommuting test matrices."""
import sympy as s
from random import Random
rng=Random(27122026)
def bracket(a,b):return a*b-b*a
def block(a,b,c,d):return a.row_join(b).col_join(c.row_join(d))
count=0
for n in range(2,7):
    Z=s.zeros(n);I=s.eye(n)
    def matrix():return s.Matrix(n,n,[rng.randint(-4,4) for _ in range(n*n)])
    for k in range(10):
        A=matrix();A=A.T*A+I
        D=matrix();D=D-D.T
        L=-bracket(D,A)/2
        assert L.T==L
        stretch=block(D,Z,Z,D)
        wave=block(Z,A,-I,Z)
        R=-bracket(stretch,wave)/2
        T=bracket(R,wave)
        assert T==block(-L,Z,Z,L)
        for r in range(1,10):
            assert R==block(Z,L**r,Z,Z)
            R=-bracket(T,R)/2
            count+=1
print("exact iterated shear identities",count)

