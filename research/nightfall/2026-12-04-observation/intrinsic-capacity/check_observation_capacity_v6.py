#!/usr/bin/env python3
"""Exact finite checks for v6; not an independent review of the general operator statements."""
from itertools import product, permutations
from fractions import Fraction as F
L = ((0,1,2,3,4),(1,0,3,4,2),(2,3,4,0,1),(3,4,1,2,0),(4,2,0,1,3))
n=len(L); X=range(n)
assert all(set(row)==set(X) for row in L)
assert all({L[a][b] for a in X}==set(X) for b in X)
fail=[]; slices=[set(),set(),set()]
for a,b,c in product(X,repeat=3):
    left=((0,b),(0,L[b][c]),(a,b),(a,L[b][c]))
    right=((b,0),(b,c),(L[a][b],0),(L[a][b],c))
    vals=lambda p: tuple(L[i][j] for i,j in p)
    l,r=vals(left),vals(right)
    assert l[:3]==r[:3]
    bad=L[L[a][b]][c]!=L[a][L[b][c]]
    assert (l[3]!=r[3])==bad
    if bad:
        fail.append((a,b,c))
        for k in range(3): slices[k].add(tuple(v for j,v in enumerate((a,b,c)) if j!=k))
assert len(fail)==51
# Independent direct quadrangle enumeration: select two rectangles by matching the first three symbols.
Q=0
for a,aa,b,bb,c in product(X,repeat=5):
    d=L[c].index(L[a][b]); dd=L[c].index(L[a][bb]); cc=next(i for i in X if L[i][d]==L[aa][b])
    Q += L[aa][bb]!=L[cc][dd]
# All order-five groups are cyclic. Normalize alpha(0)=beta(0)=0 by translations,
# absorbed into the arbitrary symbol permutation gamma.
P=list(permutations(X)); P0=[p for p in P if p[0]==0]
best=0; witness=None
for a,b in product(P0,repeat=2):
    for g in P:
        score=sum(g[L[i][j]]==(a[i]+b[j])%n for i,j in product(X,repeat=2))
        if score>best: best=score; witness=(a,b,g)
assert Q==1176 and tuple(map(len,slices))==(16,15,16) and best==17
# Exact polynomial bracket; monotonicity on [4/5,1] is immediate.
f=lambda t: 4*t**3-2*t-1
lo=F(8846461771193,10**13); hi=F(8846461771194,10**13)
assert f(lo)<0<f(hi)
print('associativity failures',len(fail),'/',n**3)
print('bad slice counts',tuple(map(len,slices)),'of',n*n)
print('quadrangle failures',Q,'/',n**5)
print('minimum group-isotopy Hamming distance',F(n*n-best,n*n),'witness',witness)
print('c* rational bracket',(1-hi)/2,(1-lo)/2)
# V6 exact certificates: independent from the numerical cutting-plane search.
from itertools import combinations

def determinant(matrix):
    """Rational Gaussian elimination; no float, no SDP dependency."""
    a=[list(map(F,r)) for r in matrix]; n=len(a); det=F(1)
    for i in range(n):
        j=next((j for j in range(i,n) if a[j][i]),None)
        if j is None:return F(0)
        if j!=i:a[i],a[j]=a[j],a[i];det=-det
        pivot=a[i][i];det*=pivot
        for j in range(i+1,n):
            v=a[j][i]/pivot
            for k in range(i+1,n):a[j][k]-=v*a[i][k]
            a[j][i]=0
    return det

def gram_certificate(T,W,h):
    k=len(W); Q=[[int(i==j)*h[i] for j in range(2*k)] for i in range(2*k)]
    for i,j in product(range(k),repeat=2):Q[i][k+j]=Q[k+j][i]=-W[i][j]
    v=F(2*sum(T[i][j]*W[i][j] for i,j in product(range(k),repeat=2))-sum(h),4*sum(abs(x) for r in W for x in r))
    return Q,v
TP=((1,1,0),(0,1,1),(1,0,0))
WP=((650,1000,-256),(-167,650,422),(422,-256,145)); h=(1396,908,313,908,1396,313)
Q,bound=gram_certificate(TP,WP,h)
minors=[determinant([r[:k] for r in Q[:k]]) for k in range(1,7)]
assert minors==[1396,1267568,396748784,2252083388,10879325248,26618300928]
assert all(m>0 for m in minors) and bound==F(17,256)
TC=tuple(tuple(int(i!=j) for j in range(3)) for i in range(3))
WC=tuple(tuple(2-3*int(i==j) for j in range(3)) for i in range(3))
Q2,bound2=gram_certificate(TC,WC,(3,)*6)
# All principal minors, rather than a floating eigensolver, also check semidefinite C6.
assert all(determinant([[Q2[i][j] for j in idx] for i in idx])>=0 for k in range(1,7) for idx in combinations(range(6),k))
assert bound2==F(1,10)
rp=((0,1),(1,2),(2,0)); cp=((1,3),(2,4),(3,2))
assert tuple(tuple(int(L[a][b]==L[aa][bb]) for b,bb in cp) for a,aa in rp)==TC
print('V6 path certificate minors:',minors,'bound:',bound)
print('V6 cycle certificate bound:',bound2,'explicit L5 witness verified')
# Audit regular-graph extension via direct induced-pattern search on all 4x4 binary matrices.
# A direct submatrix scan (not the constructive argument) is the checker.
regular=nontrivial=0
for mask in range(1<<16):
    r=[(mask>>(4*i))&15 for i in range(4)]; k=r[0].bit_count()
    if not all(x.bit_count()==k for x in r):continue
    if not all(sum((x>>j)&1 for x in r)==k for j in range(4)):continue
    regular+=1
    bad=any((x&y) and (x^y) for x,y in combinations(r,2))
    if not bad:continue
    nontrivial+=1
    found=False
    for ii in combinations(range(4),3):
        for jj in combinations(range(4),3):
            t=[[int(bool(r[i]&(1<<j))) for j in jj] for i in ii]
            rs=sorted(map(sum,t)); cs=sorted(sum(t[i][j] for i in range(3)) for j in range(3))
            # C6 iff all degrees 2; P6 iff two degree 2 and one degree 1
            # per side, and connected (exclude disconnected C4 + single edge).
            if rs==cs==[2,2,2]:found=True
            if rs==cs==[1,2,2] and len({tuple(x) for x in t})==3:found=True
    assert found
print('regular 4x4 binary matrices:',regular,'non-biclique:',nontrivial,'all pattern extensions passed')
# Exact upper-witness check: uniform cyclic isotope differences and spectral projections.
from collections import Counter
assert Counter((p[0]-p[1])%n for p in P)==Counter({j:30 for j in range(1,n)})
cells=list(product(X,repeat=2)); N=n*n
I=[[F(i==j) for j in range(N)] for i in range(N)]
J=[[F(1) for _ in cells] for _ in cells]
R=[[F(a==c) for c,d in cells] for a,b in cells]; C=[[F(b==d) for c,d in cells] for a,b in cells]
S=[[F(L[a][b]==L[c][d]) for c,d in cells] for a,b in cells]
P0=[[J[i][j]/N for j in range(N)] for i in range(N)]
PS=[[S[i][j]/n-P0[i][j] for j in range(N)] for i in range(N)]
PR=[[R[i][j]/n-P0[i][j] for j in range(N)] for i in range(N)]
PC=[[C[i][j]/n-P0[i][j] for j in range(N)] for i in range(N)]
PO=[[I[i][j]-P0[i][j]-PS[i][j]-PR[i][j]-PC[i][j] for j in range(N)] for i in range(N)]
projs=[P0,PS,PR,PC,PO]
for ia,A in enumerate(projs):
    for ib,B in enumerate(projs):
        for i,j in product(range(N),repeat=2):
            assert sum(A[i][k]*B[k][j] for k in range(N))==(A[i][j] if ia==ib else 0)
K=[[I[i][j]+(J[i][j]-R[i][j]-C[i][j]+I[i][j])/F(n-1) for j in range(N)] for i in range(N)]
lp=F(n-1)-F(1,n-1); ln=F(n,n-1)
for i,j in product(range(N),repeat=2):assert S[i][j]-K[i][j]==lp*PS[i][j]-ln*PO[i][j]
assert all(lp*PS[i][i]==ln*PO[i][i]==F(3,5) for i in range(N))
print('L5 finite-dimensional simulator error:',F(3,5))
# Exact rational logarithm enclosure using the atanh expansion with geometric tail.
def log_bounds(x,terms=70):
    z=(x-1)/(x+1); z2=z*z; power=z; partial=F(0)
    for j in range(terms):partial+=2*power/(2*j+1);power*=z2
    tail=2*abs(power)/((2*terms+1)*(1-z2))
    return partial-tail,partial+tail

def add(*a):return sum(x[0] for x in a),sum(x[1] for x in a)
def mul(a,b):
    p=[x*y for x,y in product(a,b)];return min(p),max(p)
def neg(a):return -a[1],-a[0]
def div(a,b):assert b[0]>0;return mul(a,(1/b[1],1/b[0]))
def scale(x,a):return mul((x,x),a)
def ell(p):return add(scale(1-p,log_bounds(1-p)),scale(2*p-1,log_bounds(p)),scale(-p,log_bounds(1+p)),scale(p,log_bounds(F(2))))
p_lo=F(40717287909979261,10**17);p_hi=F(40717287909979263,10**17)
assert ell(p_lo)[0]>0 and ell(p_hi)[1]<0
pp=(p_lo,p_hi); qq=(1-p_hi,1-p_lo)
def log_interval(a):return log_bounds(a[0])[0],log_bounds(a[1])[1]
cap=div(add(neg(mul(pp,log_interval(pp))),neg(mul(qq,log_interval(qq))),log_interval((1+p_lo,1+p_hi))),log_bounds(F(2)))
assert F(1467791704660937,10**15)<cap[0]<=cap[1]<F(1467791704660939,10**15)
print('p* in (0.40717287909979261, 0.40717287909979263)')
print('capacity in (1.467791704660937, 1.467791704660939)')
print('all exact V6 checks passed')
