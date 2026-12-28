"""Exact replay: Alpoge–Fable Keller map, all fiber charts, boundary limits,
finite-field census, and adaptive four-direction recovery. SymPy for symbolic
identities; finite-field tests use direct modular integer arithmetic."""
from collections import Counter, defaultdict
from itertools import product
import sympy as s
x,y,z,a,b,c,t,r,u,v=s.symbols("x y z a b c t r u v")
F=s.Matrix([(1+x*y)**3*z+y**2*(1+x*y)*(4+3*x*y),
            y+3*x*(1+x*y)**2*z+3*x*y**2*(4+3*x*y),
            2*x-3*x**2*y-x**3*z])
assert s.expand(F.jacobian([x,y,z]).det())==-2
p0=(0,0,-s.Rational(1,4)); p1=(1,-s.Rational(3,2),s.Rational(13,2)); p2=(-1,s.Rational(3,2),s.Rational(13,2))
for p in (p0,p1,p2): assert tuple(F.subs(dict(zip((x,y,z),p))))==(-s.Rational(1,4),0,0)
P=c*t**3-2*t*t+b*t-2*a; D=s.diff(P,t)
fsub=dict(zip((a,b,c),F))
assert s.factor(P.subs(fsub,simultaneous=True).subs(t,y+1/x))==0
assert s.factor(D.subs(fsub,simultaneous=True).subs(t,y+1/x)-2/x)==0
X=2/D; Y=t-D/2; Z=(2*X-3*X*X*Y-c)/X**3
for expr,target in zip(F,(a,b,c)):
    num=s.together(expr.subs({x:X,y:Y,z:Z},simultaneous=True)-target).as_numer_denom()[0]
    assert s.rem(num,P,t)==0
# Three-root chart and generic one-infinity limit.
S=r+u+v
a0=r*u*v/S; b0=2*(r*u+r*v+u*v)/S; c0=2/S
def source(root,other1,other2):
    xx=S/((root-other1)*(root-other2))
    yy=root-1/xx
    zz=(2*xx-3*xx*xx*yy-c0)/xx**3
    return tuple(map(s.factor,(xx,yy,zz)))
roots=[source(r,u,v),source(u,r,v),source(v,r,u)]
for p in roots:
    for expr,target in zip(F,(a0,b0,c0)):
        assert s.factor(expr.subs(dict(zip((x,y,z),p)),simultaneous=True)-target)==0
lim=tuple(s.limit(expr,r,s.oo) for expr in roots[0])
assert s.factor(lim[0])==0
assert s.factor(lim[1]-2*(u+v))==0
assert s.factor(lim[2]-(u*v-16*(u+v)**2))==0
for i in (1,2):
    lim=tuple(s.limit(expr,r,s.oo) for expr in roots[i])
    assert lim[0]!=0
    for expr,target in zip(F,(u*v,2*(u+v),0)):
        assert s.factor(expr.subs(dict(zip((x,y,z),lim)),simultaneous=True)-target)==0
# Exponent constraints on units from the three infinity charts.
M=s.Matrix([[1,1,0,1],[1,0,1,1],[0,1,1,1]])
assert M.nullspace()==[s.Matrix([-s.Rational(1,2)]*3+[1])]
print('symbolic determinant, three rational collisions, inverse-chart congruences, boundary and unit matrix: PASS',flush=True)

# Complete prime-field source census and exact target-adaptive direction tests.
rows=0;directions=0
for q in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61):
    fibers=defaultdict(list)
    for X0 in range(q):
        x2=X0*X0%q; x3=x2*X0%q
        for Y0 in range(q):
            t0=X0*Y0%q; U=(1+t0)%q
            c1=Y0*Y0*U*(4+3*t0)%q
            c2=(Y0+3*X0*Y0*Y0*(4+3*t0))%q
            c3=(2*X0-3*x2*Y0)%q
            d1=U**3%q; d2=3*X0*U*U%q
            for Z0 in range(q):
                F0=((c1+d1*Z0)%q,(c2+d2*Z0)%q,(c3-x3*Z0)%q)
                fibers[F0].append((X0,Y0,Z0))
    n3=(q**3-q*q+2*q-2*(q if q==3 else 1))//6
    counts=Counter(map(len,fibers.values()))
    counts[0]=q**3-len(fibers)
    assert counts==Counter({0:2*n3,1:q**3-3*n3,3:n3})
    for pts in fibers.values():
        assert len({(p[0],p[1]) for p in pts})==len(pts)
        # [1+x*y:x] labels a projective root, normalized to t or infinity.
        labels={ (p[1]+pow(p[0],-1,q))%q if p[0] else None for p in pts }
        assert len(labels)==len(pts)
        if len(pts)==3:
            assert any(len({(A*p[0]+B*p[1])%q for p in pts})==3 for A,B in [(1,0),(0,1),(1,1),(1,2)])
            directions+=1
    rows+=q**3
    print(q,dict(sorted(counts.items())),flush=True)
print('prime-field points:',rows,'triple fibers checked for adaptive separation:',directions)
# Polynomial decoder certificate.
U=1+x*y
AA=sum(s.binomial(5,j)*U**(j-3)*(-x*y)**(5-j) for j in range(3,6))
BB=sum(s.binomial(5,j)*U**j*(-1)**(5-j)*x**(2-j)*y**(5-j) for j in range(3))
assert s.expand(AA*U**3+BB*x**3)==1
assert s.expand(AA*(F[0]-y*y*U*(4+3*x*y))+BB*(2*x-3*x*x*y-F[2]))==z
print('polynomial decoder: PASS')
# Extension fields, with explicit irreducible quadratics/cubic.
for p,mod in [(3,[1,0,1]),(5,[2,0,1]),(3,[2,2,0,1]),(7,[1,0,1])]:
    d=len(mod)-1;q=p**d
    for i in range(p):assert sum(a*i**k for k,a in enumerate(mod))%p!=0
    digits=[[(i//p**k)%p for k in range(d)] for i in range(q)]
    def enc(ds):return sum((a%p)*p**k for k,a in enumerate(ds))
    add=[[enc([a+b for a,b in zip(A,B)]) for B in digits] for A in digits]
    neg=[enc([-a for a in A]) for A in digits]
    def mul0(A,B):
        out=[0]*(2*d-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):out[i+j]+=a*b
        for k in range(2*d-2,d-1,-1):
            v=out[k]%p
            for j,c in enumerate(mod[:-1]):out[k-d+j]-=v*c
        return enc(out[:d])
    mul=[[mul0(A,B) for B in digits] for A in digits]
    inv={i:mul[i].index(1) for i in range(1,q)}
    def sm(*xs):
        v=0
        for i in xs:v=add[v][i]
        return v
    def pr(*xs):
        v=1
        for i in xs:v=mul[v][i]
        return v
    fibers=defaultdict(list)
    for X0,Y0,Z0 in product(range(q),repeat=3):
        xy=pr(X0,Y0);U=sm(1,xy);h=sm(4%p,pr(3%p,xy))
        a0=sm(pr(U,U,U,Z0),pr(Y0,Y0,U,h))
        b0=sm(Y0,pr(3%p,X0,U,U,Z0),pr(3%p,X0,Y0,Y0,h))
        c0=sm(pr(2,X0),neg[pr(3%p,X0,X0,Y0)],neg[pr(X0,X0,X0,Z0)])
        fibers[a0,b0,c0].append((X0,Y0,Z0))
    kappa=q if p==3 else 1
    n3=(q**3-q*q+2*q-2*kappa)//6
    counts=Counter(map(len,fibers.values()));counts[0]=q**3-len(fibers)
    assert counts==Counter({0:2*n3,1:q**3-3*n3,3:n3})
    for pts in fibers.values():
        assert len({(v[0],v[1]) for v in pts})==len(pts)
        assert len({sm(v[1],inv[v[0]]) if v[0] else None for v in pts})==len(pts)
        if len(pts)==3:
            assert any(len({sm(pr(A,v[0]),pr(B,v[1])) for v in pts})==3 for A,B in [(1,0),(0,1),(1,1),(1,2)])
    print('extension q=',q,'p=',p,dict(sorted(counts.items())))
