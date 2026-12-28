"""Check polynomial obstructions against direct plane row spaces using integer operations.
In this file subscripts in range start at 0. Out-of-range coefficients are zero."""
from itertools import combinations, product
from fractions import Fraction as Q
from math import comb
from direct import reduce_row, spaces

def poly(X):
    g=[1]
    for x in X:
        g=[a-x*b for a,b in zip([0]+g,g+[0])]
    return g

def conv(g,v):
    o=[0]*(len(g)+len(v)-1)
    for i,a in enumerate(g):
        for j,b in enumerate(v):o[i+j]+=a*b
    return o
def coeff(g,i):return g[i]if 0<=i<len(g)else 0
def Gvalue(g,v,i,j,k):
    h=conv(g,v)
    c=lambda m:coeff(g,m)
    D=lambda m:coeff(h,m)
    a=sum(D(i+1+r)*c(j+k+1-r)for r in range(i))
    for b in range(1,i+2):
        t=j+k+1+b
        a+=c(i+1-b)*((D(t) if k-j<=b else 0)+sum(coeff(v,r)*c(t-r)for r in range(b)))
    return a

def vectors(p,X):
    n=len(X);g=poly(X)
    if n==p+2:
        return [[0]*r+[1]for r in range(p-2)]
    if n>=p+4:return []
    assert n==p+3
    # Complement the root set to 0 and all sign pairs.
    b={abs(x) for x in X if x}
    missing=({0}|b|{-x for x in b})-set(X)
    return [[0]*(2*r)+poly(missing) for r in range(max(0,p-1-len(b)))]
def deficiency(p,g):
    n=len(g)-1
    if n>=p+4:return 0
    assert n==p+2
    if g[0] or p>=6:return p-2
    if p==3:return 0
    if p==4:return 1
    return 2 if g[2]*g[6]==2*g[1] and g[1]*g[4]==g[2]*g[3] else 3

def matrix_test(p,X):
    n=len(X)
    A,R,_=spaces(p,X,3)
    C=A.copy()
    for row in R.values():reduce_row(C,row)
    gap=comb(p,3)+len(A)-len(C)
    relations={}
    g=poly(X)
    for V in vectors(p,X):
        row={}
        equation={}
        for t,(i,j,k) in enumerate(combinations(range(p),3)):
            z=Gvalue(g,V,i,j,k)
            if z:
                row[t]=z
                for a,b in R.get((i,j,k),{}).items():
                    equation[a]=equation.get(a,0)+z*b
        reduce_row(relations,row)
        assert not reduce_row(A,{a:b for a,b in equation.items()if b},False),(p,X,V)
    assert gap==len(relations),(gap,len(relations),p,X)
    if n==p+2:assert gap==deficiency(p,g)
    if n==p+3:assert gap==max(0,p-1-len({abs(x)for x in X if x}))
    return gap

def val(f,t):
    y=0
    for c in reversed(f):y=y*t+c
    return y
def rational_test():
    seen=0
    for p in range(3,10):
        for k in [2,3]:
            n=p+k
            X=[Q(2*i-n+1,3)for i in range(n)]
            if k==2:X[0]=Q(-29,7)
            g=poly(X)
            for v in vectors(p,X):
                h=conv(g,v)
                weights=[1/val([i*c for i,c in enumerate(g)][1:],t) for t in X]
                def ls(i,t):return val(g[i+1:],t)
                def B(i,t):
                    return val(v,t)*ls(i,t)-t**i*val(h[2*i+1:],t)
                for i,j,l in combinations(range(p),3):
                    z=sum(w*(B(i,t)*ls(j,t)*ls(l,t)+B(j,t)*ls(i,t)*ls(l,t)
                         +B(l,t)*ls(i,t)*ls(j,t)-2*val(v,t)*ls(i,t)*ls(j,t)*ls(l,t))
                         for t,w in zip(X,weights))
                    assert z==Gvalue(g,v,i,j,l)
                    seen+=1
    print('Weighted sums equal coefficient formula on rational grids:',seen)
def exceptional():
    g=[0,-1,1,24,-24,-25,-2,1]
    points=[-3,Q(-5,2),-1,0,Q(2,5),1,7]
    values=[val(g[1:],x)for x in points]
    assert all(x*y<0 for x,y in zip(values,values[1:]))
    basis={}
    for V in ([1],[0,1],[0,0,1]):
        row={m:Gvalue(g,V,*t)for m,t in enumerate(combinations(range(5),3))}
        reduce_row(basis,{a:b for a,b in row.items() if b})
    assert len(basis)==deficiency(5,g)==2
    print('Seven-node exception. Signs at rational endpoints:',*[str(u)for u in values])
    print('Rank of displayed obstruction family for the exception:',len(basis))
def main():
    count=0
    for p in range(3,9):
        for k in (2,3):
            n=p+k
            a=tuple(range(n));b=tuple(range(1,n+1))
            c=tuple(range(-n//2+1,-n//2+1+n))
            if n%2==0:c=tuple(x for x in range(-n//2,n//2+1) if x)
            e=tuple(range(1,n))+(0 if p==3 else -2,)
            tests=sorted(set([a,b,c,e]))
            ranks=[matrix_test(p,X)for X in tests]
            count+=len(tests)
            print('p,k',p,k,'full row-space comparisons, cubic defects',*ranks,flush=True)
    print('All proposed relations annihilate the actual restriction and span its annihilator:',count,'cases.')
    rational_test()
    exceptional()
    print('PASS dual family and direct plane comparisons')
if __name__=='__main__':
    if not __debug__: raise SystemExit('assertions required')
    main()
