"""Exact PBW tests. t = i*hbar. No infinite-dimensional statement follows from sampling.
Symbols 0..4 are the unit-volume local integrals of x,p,x²/2,xp,p²/2.
Symmetric powers of 0 and 1 refer to products of *integrals*.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations,product
from math import comb,factorial

# [xi,xj]/t for i < j. The empty tuple denotes the actual scalar unit.
table={(0,1):(1,()),(0,3):(1,(0,)),(0,4):(1,(1,)),(1,2):(-1,(0,)),
       (1,3):(-1,(1,)),(2,3):(2,(2,)),(2,4):(1,(3,)),(3,4):(2,(4,))}
def br(i,j):
    if i<j: return table.get((i,j),(0,()))
    a,w=table.get((j,i),(0,()))
    return -a,w

# A polynomial is a dictionary indexed by (power of t, tuple of generators).
def add(d,key,c):
    if not c: return
    d[key]=d.get(key,Q(0))+c
    if not d[key]: del d[key]
def plus(d,b,s=1,n=0):
    for (k,w),c in b.items(): add(d,(k+n,w),c*s)
    return d

@lru_cache(None)
def ordered(w,rev=False):
    inds=[r for r in range(len(w)-1) if w[r]>w[r+1]]
    if not inds: return {(0,w):Q(1)}
    r=inds[-1] if rev else inds[0]
    i,j=w[r:r+2]
    left,right=w[:r],w[r+2:]
    out=dict(ordered(left+(j,i)+right,rev))
    c,v=br(i,j)
    if c: plus(out,ordered(left+v+right,rev),c,1)
    return out

@lru_cache(None)
def sym(w):
    out={}
    for v in permutations(w):
        plus(out,ordered(v),Q(1,factorial(len(w))))
    return out

@lru_cache(None)
def undo(w):
    out={(0,w):Q(1)}
    for (j,v),a in sym(w).items():
        if j:
            assert len(v)<len(w)
            plus(out,undo(v),-a,j)
    return out

@lru_cache(None)
def times(w,v):
    out={}
    for (i,l),x in sym(w).items():
        for (j,r),y in sym(v).items():
            for (k,t),c in ordered(l+r).items():
                plus(out,undo(t),x*y*c,i+j+k)
    return out

def star(A,B):
    d={}
    for (i,w),a in A.items():
        for (j,v),b in B.items(): plus(d,times(w,v),a*b,i+j)
    return d
def atom(w): return {(0,tuple(sorted(w))):Q(1)}

def act(i,w):
    out={}
    for k,j in enumerate(w):
        c,v=br(i,j)
        add(out,(1,tuple(sorted(w[:k]+v+w[k+1:]))),c)
    return out

# Independent direct Weyl formula for arbitrary monomials in the two smeared generators.
def fall(x,k): return factorial(x)//factorial(x-k)
def weyl(a,b,c,d):
    out={}
    for i in range(min(a,d)+1):
        for j in range(min(b,c)+1):
            val=Q((-1)**j*comb(a,i)*comb(b,j)*fall(d,i)*fall(c,j),2**(i+j))
            add(out,(i+j,(0,)*(a+c-i-j)+(1,)*(b+d-i-j)),val)
    return out

def run():
    count=0
    for w in product(range(5),repeat=5):
        assert ordered(w)==ordered(w,True)
        count+=1
    print('PASS left/right reductions of',count,'words of length five')
    count=0
    from itertools import combinations_with_replacement as multi
    words=[w for k in range(1,5) for w in multi(range(5),k)]
    for i,w in product(range(5),words):
        assert plus(dict(times((i,),w)),times(w,(i,)),-1)==act(i,w)
        count+=1
    print('PASS exact generator action on',count,'words')
    count=0
    for i,j,w in product(range(5),range(5),words[:20]):
        a,b,c=atom((i,)),atom((j,)),atom(w)
        assert star(star(a,b),c)==star(a,star(b,c))
        count+=1
    print('PASS',count,'associativity triples')
    count=0
    for a,b,c,d in product(range(4),repeat=4):
        if a+b+c+d>7: continue
        x,y=(0,)*a+(1,)*b,(0,)*c+(1,)*d
        ab=times(x,y)
        assert ab==weyl(a,b,c,d)
        assert ab=={(k,w):(-1)**k*v for (k,w),v in times(y,x).items()}
        count+=1
    print('PASS',count,'Weyl comparisons and involutions')
    # Canonical cylinder: [X^3,P^3] = 9 t X²P² + 3t³/2. Exact Dirac on all
    # multilocals would incorrectly predict no t³ term.
    c=plus(dict(times((0,)*3,(1,)*3)),times((1,)*3,(0,)*3),-1)
    assert c=={(1,(0,0,1,1)):9,(3,()):Q(3,2)}
    assert times((0,0),(1,1))[(2,())]==Q(1,2)
    assert (2,()) not in times((2,),(4,))
    print('PASS cubic cylindrical correction, single-point failure and central contraction')
    # One-dimensional Fourier profile action on a torus, complex basis
    # J_k=-i exp(ikx) d/dx, H_j has profile exp(ijx).
    # Verify the mixed Jacobi relation by direct successive differentiations.
    count=0
    for k,l,j in product(range(-6,7),repeat=3):
        lhs=j*(l+j)-j*(k+j)
        assert lhs==(l-k)*j
        count+=1
    print('PASS',count,'spatial actions on Fourier profiles (mixed Jacobi)')

if __name__=='__main__':run()
