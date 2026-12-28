"""Small exact calculations for the finite-test variance formulas.
Use UNNORMALIZED occupation vectors, hbar=2, and R=P/i.
Do not truncate creation or annihilation: sparse vectors have finite support."""
from itertools import product
from math import factorial,prod
from fractions import Fraction as Fr
from random import Random
from collections import defaultdict
import sympy as sp
rng=Random(7769)
def plus(*terms):
    out=defaultdict(int)
    for w,v in terms:
        for k,y in v.items():out[k]+=w*y
    return {k:v for k,v in out.items() if v}
def op(i,s,v):
    a=defaultdict(int)
    for x,val in v.items():
        u=list(x);u[i]+=1;a[tuple(u)]+=val
        if x[i]:
            u[i]-=2;a[tuple(u)]+=s*x[i]*val
    return dict(a)
def quad(B,C,v):
    return plus(*[(Fr(w,2),op(i,s,op(j,s,v))) for i in range(len(B)) for j in range(len(B))
            for s,w in ((1,C[i][j]),(-1,-B[i][j])) if w])
def center(H,v):
    im=H(v)
    return sum(w*w*prod(factorial(t) for t in u) for u,w in im.items() if any(u))
def comm(H,Q,v):
    return plus((1,H(Q(v))),(-1,Q(H(v))))
count=operators=0
for n in range(1,5):
    for case in range(10):
        raw=[[rng.randrange(-3,4) for _ in range(n)] for _ in range(n)]
        A=[[raw[i][j]+raw[j][i] for j in range(n)] for i in range(n)]
        I=[[int(i==j) for j in range(n)] for i in range(n)]
        D=[[A[i][j]-I[i][j] for j in range(n)] for i in range(n)]
        empty={(0,)*n:1}
        vals={}
        for mask in range(1<<n):
            S=[i for i in range(n) if mask>>i&1]
            C=[[A[i][j] if i in S or j in S else I[i][j] for j in range(n)] for i in range(n)]
            H=lambda v:quad(I,C,v)
            val=center(H,empty);vals[mask]=val
            assert 2*val==sum(D[i][j]**2 for i in range(n) for j in range(n) if i in S or j in S)
            for i in S:
                for v in [empty,op(0,1,empty),op(n-1,-1,op(0,1,empty))]:
                    assert comm(H,lambda u:op(i,1,u),v)==plus((2,op(i,-1,v)))
                    assert comm(H,lambda u:op(i,-1,u),v)==plus(*[(2*A[j][i],op(j,1,v)) for j in range(n)])
                    operators+=2
            count+=1
        for a,b in product(vals,repeat=2):
            assert vals[a]+vals[b]>=vals[a|b]+vals[a&b]
print("occupation-space menus",count,"exact commutators",operators)
# Cross-check general, nonidentical test spaces by solving for one-particle and
# two-particle amplitudes with rational linear equations, independently of the sum of complements.
def sym(n):
    out=[]
    for i in range(n):
        for j in range(i,n):
            x=sp.zeros(n);x[i,j]=x[j,i]=1;out.append(x)
    return out
def vec(A):return A.reshape(A.rows*A.cols,1)
def minimum_sq(origin,span):
    if not span:return origin.dot(origin)
    B=sp.Matrix.hstack(*span).columnspace()
    if not B:return origin.dot(origin)
    M=sp.Matrix.hstack(*B)
    r=origin-M*(M.T*M).inv()*M.T*origin
    return r.dot(r)
def freecols(X):
    u=X.T.nullspace()
    return [vec(a*b.T+b*a.T) for i,a in enumerate(u) for b in u[i:]]
samples=0
for n in range(2,5):
    for l in range(12):
        random=lambda k:sp.Matrix(n,k,[rng.randint(-2,2) for _ in range(n*k)])
        F=random(l%n+1);G=F if l%4==0 else random((l+1)%n+1)
        R=random(n);A=R.T+R
        d=minimum_sq(vec(A-sp.eye(n)),freecols(F)+freecols(G))
        basis=sym(n)
        sz=len(basis)
        cols=[vec((B*F).row_join(B*G)) for B in basis]+[vec((-B*F/2).row_join(B*G/2)) for B in basis]
        mat=sp.Matrix.hstack(*cols)
        ans,symb=mat.gauss_jordan_solve(vec(F.row_join(A*G)))
        Y=sp.Matrix.hstack(*[vec(B) for B in basis])*ans[sz:,:]
        val=minimum_sq(Y.subs({a:0 for a in symb}),[Y.diff(t) for t in symb])
        assert d==val
        samples+=1
print("mixed test-space optima",samples)
# Deleting a cross term would understate the answer in the one-test example.
assert 1+2*2**2==9
