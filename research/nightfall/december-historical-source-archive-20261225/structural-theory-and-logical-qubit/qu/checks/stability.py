"""Stress the stability proof with integer amplitudes and rational witnesses.

Physical columns 1,2,2,4,4,5 on messages (a,b,t), in that order. The
phase is ((-7+24i)/25)^(bt). The label is t. No numerical linear algebra.
"""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")

def mul(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]

def conj(a):
    return a[0],-a[1]

def dot(u,v):
    a=b=0
    for j,x in u.items():
        if j in v:
            r,s=mul(conj(x),v[j])
            a+=r
            b+=s
    return a,b

def norm2(u):
    return dot(u,u)[0]

def add(u,v,c=(1,0)):
    w=u.copy()
    for j,x in v.items():
        a,b=w.get(j,(0,0))
        r,s=mul(x,c)
        w[j]=a+r,b+s
    return {j:z for j,z in w.items() if z!=(0,0)}

def act(u,X,Z=0,scale=(1,0)):
    return {j^X:mul(z,scale if (j&Z).bit_count()%2==0 else (-scale[0],-scale[1]))
            for j,z in u.items()}

def O(u,k,wrong=False):
    # Observable times 25. The relative phase on the two label halves
    # is fixed for k=3. At k=4 one extra physical bit resolves b.
    w={}
    for j,z in u.items():
        t=j&8
        p=(15,20) if k==3 else ((-7,24) if j&2 else (25,0))
        w[j^56]=mul(z,conj(p) if bool(t)^wrong else p)
    return w

cols=(1,2,2,4,4,5)
def encode(x):
    return sum(1<<j for j,c in enumerate(cols) if (x&c).bit_count()%2)

code=set(map(encode,range(8)))
U=[{encode(x):((-7,24) if x&2 and x&4 else (25,0))
    for x in range(4*t,4*t+4)} for t in (0,1)]
plus,minus=add(*U),add(*U,(-1,0))
assert norm2(plus)==norm2(minus)==5000 and dot(plus,minus)==(0,0)
assert [x for x in range(4,8) if encode(x).bit_count()<=3]==[4,5]
assert {j for j in range(64) if all((j&b).bit_count()%2==0 for b in (6,24,41))}==code
# The hidden bit gives two terms with relative phase (-7+24i)/25.
for g in (4,5):
    entries={}
    for x in range(4):
        key=encode(x)&encode(g)
        entries[key]=add({0:entries.get(key,(0,0))},{0:U[1][encode(x^g)]})[0]
    assert len(entries)==2 and all(mul(z,conj(z))==(900,0) for z in entries.values())
    assert F(2*30,100)==F(3,5)

# (shift, physical Z, real or imaginary multiplier, nonnegative weight / 25)
basis=[[(33,0,(1,0),25)],[(6,0,(1,0),9),(6,8,(1,0),16),
                         (6,2,(0,1),12),(6,20,(0,-1),12)]]
lengths=[]
for g,terms in enumerate(basis,1):
    length=F(sum(w for x,z,q,w in terms),25)
    lengths.append(length)
    for x,z,q,w in terms:
        assert (x|z).bit_count()<=3 and x==encode(g)
        assert ((x&z).bit_count()%2)==abs(q[1])
    for j in range(8):
        v={encode(j):plus[encode(j)]}
        T={}
        for x,z,q,w in terms:
            T=add(T,act(v,x,z,q),(w,0))
        assert T=={encode(j^g):mul((25,0),plus[encode(j^g)])}
B=3+sum(l+F(3,2)*(l-1) for l in lengths)
assert lengths==[1,F(49,25)] and B==F(37,5)

def competitors():
    yield plus
    yield minus
    yield from U
    for j in range(64):
        yield {j:(1,0)}
        for a,c in product((1,19),((1,0),(0,1),(-1,2))):
            yield add(act(plus,0,0,(a,0)),{j:c})
    for j in range(1,32):
        yield {i:((i*j+2*j+1)%19-9,(i*i*j+3)%11-5) for i in range(64)}

for k,nu in ((3,F(3,5)),(4,F(1))):
    for t,u in enumerate(U):
        assert dot(U[1-t],O(u,k))==(25*2500*nu,0)
        assert dot(u,O(u,k))==(0,0)
        assert O(O(u,k),k)==act(u,0,0,(625,0))
    assert dot(U[1],O(U[0],k,True))!=(25*2500*nu,0)
    total=0
    for v in competitors():
        N=norm2(v)
        def expval(a,den=1):
            z=dot(v,a)
            assert z[1]==0
            return F(z[0],den*N)
        def mass(a):
            z=dot(a,v)
            return F(mul(z,conj(z))[0],norm2(a)*N)
        p=1-F(norm2({j:a for j,a in v.items() if j in code}),N)
        a=mass(minus)
        omega=1-a-mass(plus)
        # Delta below uses only measured Hermitian contractions. It cannot
        # exceed the largest marginal trace distance for this input.
        delta=max((1-expval(act(v,0,z)))/2 for z in (6,24,41))
        assert p<=3*delta
        for terms in basis:
            for x,z,q,w in terms:
                ref=F(dot(plus,act(plus,x,z,q))[0],5000)
                delta=max(delta,abs(ref-expval(act(v,x,z,q)))/2)
        assert 0<=p<=omega<=B*delta
        observed=expval(O(v,k),25)
        delta=max(delta,abs(nu-observed)/2)
        e=min(1,B*delta)
        # Compare the signs before squaring radical bounds.
        cross=observed-nu*(1-omega-2*a)-omega
        assert cross<=0 or cross**2<=4*(1-nu**2)*omega*(1-omega)
        residual=nu*(1-mass(plus)-e)-delta-(1-nu)*e/2
        assert residual<=0 or residual**2<=(1-nu**2)*e
        total+=1
    print("k =",k,"visibility",str(nu),"B =",str(B),"pure input checks",total)
print("Stability checks passed.")
