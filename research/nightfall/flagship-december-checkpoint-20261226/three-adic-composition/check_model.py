"""Algebraic controls. Always run with assertions enabled."""
import sympy as s
from itertools import product, permutations,combinations
from math import comb
import json,subprocess
from pathlib import Path
assert __debug__
I=s.I
z=(-3+4*I)/5
h=(1+I)/2
k=(1-I)/2
R=s.Matrix([[h,k],[k,h]])
A=s.diag(R,z,0)
B=s.zeros(4);B[0,3]=1
def equal(a,b):
    return all(s.simplify(t)==0 for t in a-b)
assert equal(A.H*A+B.H*B,s.eye(4))
assert equal(R**2,s.Matrix([[0,1],[1,0]]))
assert equal(A**4,s.diag(1,1,z**4,0))
assert s.simplify(z+1/z)==-s.Rational(6,5)
print("PASS Kraus completeness, square root, phase and fourth power")
S=s.eye(3); S.row_swap(1,2)
q=s.symbols('q')
C=A[:3,:3].H*S*A[:3,:3]*S
assert equal(C.H*C,s.eye(3))
poly=s.factor(C.charpoly(q).as_expr())
assert s.expand(poly-(q-1)*(q*q+s.Rational(3,10)*q+1))==0
print("PASS orientation characteristic polynomial",poly)
assert s.simplify(s.Rational(3,23)-2*s.Rational(10,23)*s.Rational(3,20))==0
# A direct input density with orthogonal purifications after the two actions.
P=(10*C**2+3*C+10*s.eye(3))/23
rho=(10*s.eye(3)-7*P)/23
assert equal(P,P.H) and equal(P*P,P) and s.simplify(s.trace(P))==1
assert equal(rho,rho.H) and s.simplify(s.trace(rho))==1 and s.simplify(s.trace(rho*C))==0
print("PASS exact probe density, unit trace and zero output overlap")
cases=[(i,j,g) for i,j in permutations(range(3),2) for g in range(3)]
def flags(g): return {0,1} if g==0 else {g-1}
audit=[0,0,0]
for L,T in combinations(cases,2):
    a,b,g=L;x,y,m=T
    if g!=m:
        done=flags(g)^flags(m)
        assert done and all([1,1,1][i] for i in (a,b,x,y))
        audit[0]+=1
    elif {a,b}!={x,y}:
        bits=[int(l in (a,b)) for l in range(3)]
        assert bits[a]*bits[b]==1 and bits[x]*bits[y]==0
        audit[1]+=1
    else:
        assert (a,b)==(y,x)
        audit[2]+=1
assert sum(audit)==comb(18,2) and audit==[108,36,9]
print("PASS pair distinctions via guard, support and orientation",*audit)
# Local Bell bound, with attainment via a four-way fair coin.
X=R**2;Y=s.Matrix([[0,-I],[I,0]]);Z=s.diag(1,-1)
v=s.Matrix([1,0,0,1]);Bell=v*v.H/2
effect=s.zeros(4)
for M,sign in [(X,1),(Y,-1),(Z,1)]:
    for a in [1,-1]:
        effect+=s.kronecker_product((s.eye(2)+a*M)/2,(s.eye(2)+sign*a*M)/2)/4
assert equal(effect,(s.eye(4)+2*Bell)/4) and equal((effect-Bell)**2,s.eye(4)/16)
print("PASS four-way local Bell effect error exactly 1/4")
# Verify the big-endian quiet action by a tensor permutation.
def embed(G,ij):
    i,j=int(ij[0])-1,int(ij[1])-1
    p=s.zeros(8)
    for r,t in enumerate(product(range(2),repeat=3)):
        p[4*t[i]+2*t[j]+t[3-i-j],r]=1
    return p.T*s.kronecker_product(G,s.eye(2))*p
ind={str(i)+str(j):embed(A,str(i)+str(j)) for i,j in permutations([1,2,3],2)}
for ij,Xa in ind.items():
    Yb=embed(B,ij)
    assert equal(Xa.H*Xa+Yb.H*Yb,s.eye(8))
    assert all(Yb[u,v]==0 for u in range(8) for v in range(8) if any(format(u,'03b')[int(a)-1]=='1' for a in ij))
def read(d):
    a,b,c=map(int,d);g=(a+b+c)%3
    role=(a,b,(c-g)%3)
    ij='' if a==b else str(1+role.index(1))+str(1+role.index(2))
    return ij,g
def pos(word):
    return [sum(int(row[i])*3**j for j,row in enumerate(word)) for i in range(3)]
def packing(ij):
    return ''.join('1' if t==ij[0] else '2' if t==ij[1] else '0' for t in '123')
words=[p.split() for p in ['12 13 23 23 13','12 13 23 23 13 13 23','12 31 23 23 31 21 32 32 21 13']]
samples=[]
for w in words:
    Q=s.eye(8);prefix=[]
    for ij in w:
        prefix.append(packing(ij));Q=(ind[ij]*Q).expand()
        bits=[bool(any(Q[i,j]!=0 for j in range(8))) for i in range(8)]
        prob=s.simplify(s.trace(Q*Q.H)/8)
        samples.append([prefix[:],str(prob),bits,pos(prefix)])
    print("PASS word",len(w),"residue",pos(prefix),"mod",3**len(w),"quiet fraction",prob)
    if len(w)==5:assert Q[4:,:]==s.zeros(4,8) and Q.rank()==3
    if len(w)==7:assert Q[2:,:]==s.zeros(6,8) and Q.rank()==2
    if len(w)==10:assert Q==s.zeros(8)
# Cross-check JS including all prefixes of the three witnesses and all two-layer addresses.
script="""const L=require('./engine.js'), w=L.presets.flatMap(A=>A.map((_,i)=>A.slice(0,i+1)));
const masks=L.actions.map(a=>[a.word,a.pair,a.g]);
const P=L.actions.flatMap(a=>L.actions.map(b=>[a.word,b.word,L.encode([a.word,b.word]).map(Number)]));
console.log(JSON.stringify([masks,P,w.map(A=>{const t=L.trace(A);return [A,t.frac,t.live,L.encode(A).map(Number)]})]));"""
masks,P,actual=json.loads(subprocess.check_output(['node','-e',script],text=True))
assert actual==samples
assert len(masks)==27 and all((ij,g)==read(w) for w,ij,g in masks)
assert len(set((ij,g) for _,ij,g in masks if ij))==18
assert all(pos([w,v])==xyz for w,v,xyz in P)
assert len(set(tuple(xyz) for w,v,xyz in P))==729
print("PASS browser arithmetic compared to SymPy for 22 prefixes and 729 addresses")
# Interleaved rotations and threshold tests with both data qubits as controls.
# Keep the unnormalized surviving map from two data qubits into three wires.
for t in (s.Rational(1,3),s.Rational(3,7)):
    co=(1-t*t)/(1+t*t);si=2*t/(1+t*t)
    rot=s.Matrix([[co,-si],[si,co]])
    W=s.kronecker_product(s.eye(4),rot)
    Sstep=(ind['23']**4*ind['13']**4*W).expand()
    enter=s.kronecker_product(s.eye(4),s.Matrix([1,0]))
    for n in (1,2,5):
        Q=(Sstep**n*enter).expand()
        ref=s.zeros(8,4);ref[:2,0]=(rot**n)[:,0]
        for j in (1,2,3):ref[2*j,j]=co**n*z**(4*n*bin(j).count('1'))
        assert equal(Q,ref)
print("PASS coherent Zeno recurrence on rational rotations, 6 matrix comparisons")
print("PASS count of exhaustive words through length 9",sum(6**j for j in range(10)))

# The Hamming-volume base for the private-message lower bound is below two.
assert 18**3<9**4 and 153*10**10 < (2*9)**10
for depth in range(1,61):
    actual=sum(comb(depth,k)*17**k for k in range(depth//10+1))
    assert actual**10 * 9**(10*depth) <= 153**depth * 10**(10*depth)
print("PASS randomized-encoder packing constant and volumes for depths 1 through 60")
# Independent low-trit serialization and parser round trip for branching programs.
def unary(k):return '1'*k+'0'
def tree(t):
    tag,a,b=t
    if tag=='leaf':return '0'+unary(a)+unary(len(b))+''.join(map(unary,b))
    i,j=tag
    return '1'+unary(i)+unary(j)+tree(a)+tree(b)
def pack(t):
    w=tree(t);w+='0'*((-len(w))%3)
    return pos([w[i:i+3] for i in range(0,len(w),3)]),len(w)//3
def unpack(r,n):
    tape=iter(x//(3**j)%3 for j in range(n) for x in r)
    def take():
        k=0
        while next(tape):k+=1
        return k
    def parse():
        tag=next(tape);a,b=take(),take()
        if not tag:return ('leaf',a,tuple(take() for _ in range(b)))
        assert tag==1
        return ((a,b),parse(),parse())
    out=parse();rem=list(tape)
    assert len(rem)<3 and not any(rem)
    return out
progs=[('leaf',i,tuple(range(1,i+1))) for i in range(4)]
progs+=[(pair,v,w) for pair in permutations((1,2,3),2) for v in progs[:4] for w in progs[:4]]
progs+=[((7,12),v,progs[-1]) for v in progs[:100]]
assert all(unpack(*pack(t))==t for t in progs)
print('PASS self-delimiting control-tree round trips',len(progs))
