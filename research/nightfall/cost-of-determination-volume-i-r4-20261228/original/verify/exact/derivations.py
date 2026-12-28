"""Exact finite tests of the scalar derivations by canonical Hessian matrices.
No claim about existence, continuity or positivity follows from finite truncations.
"""
from sympy import Matrix,eye,zeros
from random import Random
rng=Random(2705)
def mat(n):
    return Matrix(n,n,lambda i,j:rng.randint(-2,2))
def comm(X,Y):
    return X*Y-Y*X
def blocks(A,B,C,D):
    return A.row_join(B).col_join(C.row_join(D))

for n in range(2,7):
    I=eye(n)
    O=zeros(n)
    J=blocks(O,I,-I,O)
    for _ in range(8):
        S=mat(n)
        A=I+S.T*S
        D=mat(n)
        G=blocks(O,D.T,D,O)
        assert G*J==blocks(-D.T,O,O,D)
        E=D-D.T
        H=blocks(A,O,O,I)*J
        T=blocks(O,E.T,E,O)*J
        assert H==blocks(O,A,-I,O) and T==blocks(E,O,O,E)
        R=-comm(T,H)/2
        L=-comm(E,A)/2
        Z=comm(R,H)
        assert Z==blocks(-L,O,O,L)
        for i in range(1,9):
            assert R==blocks(O,L**i,O,O)
            assert R.T*J+J*R==zeros(2*n)
            R=-comm(Z,R)/2
print('40 exact canonical Hessian systems, general spatial and wave actions, 320 shear powers passed')
