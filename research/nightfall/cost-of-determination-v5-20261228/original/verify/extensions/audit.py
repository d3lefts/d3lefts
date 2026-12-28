"""Additional finite checks of The Cost of Determination, v4.
Run with Python 3.12 and SymPy. Only the statements supply the input constants.
"""
from itertools import combinations, product
from math import comb, gcd, ceil
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import sympy as sp
if not __debug__: raise SystemExit('Run without -O')
def sub(u,k): return [frozenset(e) for e in combinations(sorted(u),k)]
# Recompute at unit price. Failure families are bit vectors over the 512 wallets.
U=frozenset(range(1,10));A=frozenset({1,2,3,4,5});B=frozenset({1,2,6,7,8})
E=[A,B]+[e for e in sub(U,6) if not (e>=A or e>=B)]
wallet=[w for i in range(10) for w in sub(U,i)]
assert len(E)==78
for q in [1,5]:
 fail=[sum(1<<i for i,w in enumerate(wallet) if len(w&e)<q) for e in E]
 def union(L):
    f=0
    for i in L:f|=fail[i]
    return f
 def cost(f):return len(wallet[((f+1)&~f).bit_length()-1])
 full=union(range(78));C=cost(full)
 if q==1:
    assert C==4 and full.bit_count()==132
    for i in range(78):assert cost(union(set(range(78))-{i}))<4
 else:
    win=Counter((full^u).bit_count() for pair in combinations(range(78),2)
                if cost(u:=union(pair))==C)
    assert C==8 and full.bit_count()==510 and win=={0:1,3:18} and union([0,1])==full
print('1/23: 78 indispensable rows at one, 19 shortest proofs and 1 complete pair at five.')
# Unit price. The low bit in the set of feasible wallets gives C.
# Deleting one row without reducing C, then recursing, computes H exactly.
def layers(n,p):
 order=sorted(range(1<<n),key=int.bit_count)
 edges=[e for e in order if e.bit_count()>=p]
 D=1<<len(edges); nc=(1<<len(order))-1
 by=[]
 for u in range(1,p+1):
    admissible=[sum(1<<i for i,s in enumerate(order) if (e&s).bit_count()>=u) for e in edges]
    valid=[nc];cs=[0];hs=[0]
    for f in range(1,D):
        k=f&-f; w=valid[f-k]&admissible[k.bit_length()-1]
        c=order[(w&-w).bit_length()-1].bit_count();h=f.bit_count()
        g=f
        while g:
            k=g&-g;g-=k
            if cs[f-k]==c:h=min(h,hs[f-k])
        cs.append(c);hs.append(h);valid.append(w)
    by.append((cs,hs))
 for u in range(1,p):
    d=p-u; v=n-u+1
    slices={}
    for i in range(1,D):
        a=by[u-1][0][i]-u
        assert a>=0 and a+p<=by[p-1][0][i]
        ratio=F(by[u-1][1][i],by[p-1][1][i])
        slices[a]=max(slices.get(a,0),ratio)
    assert set(slices)==set(range(v-d))
    for a,ratio in slices.items():
        lo=max(F(comb(v,a)-comb(v-r,a),1+ceil(F(a,d+1-r))) for r in range(1,d+1))
        hi=F(comb(v,a),1+ceil(F(a,p)))
        assert lo<=ratio<=hi and ratio<=F(comb(v,v//2),2)
 return (D-1)*(p-1)
tests=sum(layers(n,p) for n in range(2,8) for p in range(2,n+1)
          if sum(comb(n,i) for i in range(p,n+1))<=16)
print('3: finite brackets and universal cap passed, family/demand triples',tests)
# Derive every single-grid score and stripe pattern from the 512 basis vectors,
# then compute the exact errors for all types of two-grid inputs.
from itertools import permutations
R=[[3*i+j for i in range(3) for j in range(3) if i!=a and j!=b]
   for a,b in product(range(3),repeat=2)]
B6=[[3*i+j for i in range(3) for j in range(3) if j!=p[i]] for p in permutations(range(3))]
types=Counter()
for x in product([-1,1],repeat=9):
    def avg(v):return (-1)**sum(x[i]<0 for i in v)
    r=[avg(v) for v in R];t=F(sum(map(avg,B6)),6);l=F(1+sum(r),18)
    active=tuple(int(sum(r[3*i:3*i+3])<3) for i in range(3))
    types[t,l,active]+=1
assert sum(types.values())==512
for lam in [F(2,7),F(1)]:
    worst=0
    for (t,l,i),(s,m,j) in product(types,repeat=2):
        a=list(map(sum,zip(i,j)))
        G=(5-2*sum(v>0 for v in a)+F(2,7)*a.count(2))/9
        target=lam*t*s+(1-lam)*F(9,5)*l*m
        worst=max(worst,abs(G-target))
    assert worst==4*lam/9
    print('6/7: two grids, three joint labels, lambda',lam,'maximum absolute error',worst)
# Joint masks for the coupled two-block example, grouped by row and column
# of the actual reduced off-diagonal matrix. No use of the flip counts.
columns=[4,10,24,34,34,34,50,67,77,80,86,91,92,104,109,124,127,64]
C=[sum(((x&h).bit_count()%2)<<i for i,h in enumerate(columns)) for x in range(128)]
def phase(x):
    a,b,c,d,e,q,t=[(x>>j)&1 for j in range(7)]
    return (b*q*(d+t)+b*(a+d)*(a+e)+c*q*(a+e+q)+a*t+c*q+q*t)%2
ph=list(map(phase,range(128)))
cross=[x for x in range(64,128) if C[x].bit_count()<=6]
assert cross==[65,68,72,81,93,98,126] and min(w.bit_count() for w in C[1:])==5
def classes(g):
    out={}
    for x in range(64):out.setdefault((C[x]&C[g],C[x^g]&C[g]),[]).append((ph[x],ph[x^g]))
    assert len(out)==32 and all(len(v)==2 for v in out.values())
    return list(out.values())
group=list(map(classes,cross))
coeff=set()
for u,v in product(group,repeat=2):
    sq=Counter()
    for x,y in product(u,v):
        terms=Counter((a^c)-(b^d) for (a,b),(c,d) in product(x,y))
        sq[terms[0]**2+(terms[1]-terms[-1])**2]+=1
    assert set(sq)<={4,8}
    coeff.add(sq[8])
assert max(coeff)==544
assert F(2*(1024-max(coeff)),4096)==F(15,64) and F(2*max(coeff),4096)==F(17,64)
print('12: maximum over 49 minimal-support pairs is (15+17 sqrt(2))/64. Counts of squared magnitude 8:',sorted(coeff))
# Linear response on a basis of the traceless Hermitian space.
I=sp.I
for n in range(2,8):
    A=sp.diag(*(2*F(i,n-1)-1 for i in range(n)))
    B=sp.zeros(n)
    for i in range(n-1): B[i,n-1]=B[n-1,i]=1
    # B is the book observable divided by b. Use readings in this scale.
    units=[sp.eye(n)[:,i] for i in range(n)]
    def resp(X,O,i,j,h):
        v=units[i]+h*units[j]
        return sp.expand((v.H*(I*(X*O-O*X))*v)[0]/2)
    basis=[]
    for i,j in combinations(range(n),2):
        V=units[i]*units[j].T
        basis.extend([V+V.H,I*(V-V.H)])
    for i in range(n-1):basis.append(sp.diag(*([0]*i+[1]+[0]*(n-2-i)+[-1])))
    for X in basis:
        Y=sp.zeros(n)
        for i,j in combinations(range(n),2):
            u=resp(X,A,i,j,1);v=resp(X,A,i,j,I)
            Y[i,j]=-(v+I*u)/(A[j,j]-A[i,i]);Y[j,i]=sp.conjugate(Y[i,j])
        a=[resp(Y-X,B,i,n-1,I) for i in range(n-1)]+[0]
        assert Y+sp.diag(*[x-sum(a)/n for x in a])==X
print('19: both readouts invert on every traceless basis direction in dimensions 2 through 7.')
# Matrix example and switching the sign of the CCR convention.
assert [sum(x*x for i,row in enumerate([[1,2],[2,0]]) for j,x in enumerate(row)
            if i in S or j in S) for S in [[0],[1],[0,1]]]==[9,8,9]
print('22: ordered coverage weights 9, 8, 9.')
z=(-3+4*I)/5; U=sp.Matrix([[(1+I)/2,(1-I)/2,0],[(1-I)/2,(1+I)/2,0],[0,0,z]])
S=sp.eye(3)[:,[0,2,1]]; t=sp.Symbol("t")
assert sp.expand((U.H*S*U*S).charpoly(t).as_expr()-(t-1)*(t*t+3*t/10+1))==0
print('25: reversed quiet channels have the stated characteristic polynomial.')
# Conditional prices and regularity for the curve example.
nu=1+t*t; mu=2+t; v=sp.Symbol('v'); g=(1-v*v)**(-F(1,2))
J=sp.Matrix([nu*g,nu*mu*g**2*v]).jacobian([t,v])
assert sp.simplify(J.det().subs({t:0,v:sp.Rational(3,5)})+sp.Rational(1125,1024))==0
print('35: signed Jacobian at the turn is -1125/1024.')
print('PASS all checks')

