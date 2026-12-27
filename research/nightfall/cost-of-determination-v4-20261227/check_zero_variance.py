from itertools import combinations_with_replacement
from random import Random
from sympy import Matrix, eye, zeros
r=Random(20261227)
counts=[0,0]
def span(n, cols):
    if not cols: return zeros(n,0)
    return Matrix.hstack(*cols)
def evaluate(A,F,G):
    n=A.rows; D=A-eye(n)
    # A common symmetric matrix B must satisfy B F=F and B G=A G.
    pairs=list(combinations_with_replacement(range(n),2)); E=[]
    for i,j in pairs:
        M=zeros(n);M[i,j]=M[j,i]=1; E.append(M)
    X=F.row_join(G); Y=F.row_join(A*G)
    cols=[(M*X).reshape(n*X.cols,1) for M in E]
    M=Matrix.hstack(*cols) if cols else zeros(n*X.cols,0)
    rhs=Y.reshape(n*X.cols,1)
    feasible=M.rank()==M.row_join(rhs).rank()
    # Well-definedness: F u = -G v for each relation.
    agree=all(D*G*z[F.cols:,:]==zeros(n,1) for z in X.nullspace())
    mixed=F.T*D*G==zeros(F.cols,G.cols)
    assert feasible==(agree and mixed)
    counts[int(feasible)]+=1
for k in range(360):
    n=2+r.randrange(4); f=r.randrange(n+1); g=r.randrange(n+1)
    if k%4==0:
        F=eye(n)[:,:f];G=eye(n)[:,n-g:];A=eye(n)
        for i in range(f,n): A[i,i]+=r.randrange(3)
    elif k%4==1:
        F=eye(n)[:,:f];G=eye(n)[:,:g];A=eye(n)
        for i in range(max(f,g),n): A[i,i]+=r.randrange(3)
    else:
        F=span(n,[Matrix([r.randrange(-2,3) for _ in range(n)]) for _ in range(f)])
        G=span(n,[Matrix([r.randrange(-2,3) for _ in range(n)]) for _ in range(g)])
        F=span(n,F.columnspace());G=span(n,G.columnspace())
        L=Matrix(n,n,lambda i,j:r.randrange(-2,3));A=L+L.T
    evaluate(A,F,G)
print({"cases":sum(counts),"zero_variance":counts[1],"positive_variance":counts[0]})
