"""Test the critical cubic obstruction by values on every node.
No division by the node, including when it is zero.
"""
from fractions import Fraction
from math import prod
from itertools import combinations
def at(P,x):return sum(c*x**i for i,c in enumerate(P))
def monic(X):
    p=[1]
    for x in X:
        p=[a-x*b for a,b in zip([0]+p,p+[0])]
    return p
def mult(a,b):
    y=[0]*(len(a)+len(b)-1)
    for i,s in enumerate(a):
        for j,t in enumerate(b):y[i+j]+=s*t
    return y
def screen(X,p,V):
    n=len(X)
    g=monic(X);G=mult(g,V)
    m=len(G)-1
    assert n==p+2 and m<=2*p-3 and not any(G[::2])
    def val(P,t,a):return at(P[a+1:],t)
    i=int(0 in X);j=(m-3)//2;l=j+1
    assert i<j<l<p
    off={(s,t,r):0 for s,t in combinations(range(p),2) for r in range(3)}
    ob=0
    for z in X:
        denom=prod(z-x for x in X if x!=z)
        A=[val(g,z,b) for b in range(p)]
        Vz=at(V,z)
        # B_s by the original partial sum
        B=[]
        for s in range(p):
            coeff=[]
            for a in range(p-2):
                v=sum(V[h]*g[s+a+1-h] for h in range(min(a+1,len(V))) if s+a+1-h<=n)
                if a>=s and s+a+1<=m:v-=G[s+a+1]
                coeff.append(v)
            B.append(at(coeff,z))
        for s,t,r in off:
            off[s,t,r]+=Fraction((B[s]*A[t]+B[t]*A[s]-Vz*A[s]*A[t])*z**r,denom)
        ob+=Fraction(B[i]*A[j]*A[l]+B[j]*A[i]*A[l]+B[l]*A[i]*A[j]-2*Vz*A[i]*A[j]*A[l],denom)
    assert all(not v for v in off.values())
    assert ob==g[i]*(G[m]+(V[0] if m==n else 0))!=0
    return len(off)
if __name__=='__main__':
    count=checks=zero=0
    for p in range(5,18):
        n=p+2
        for b in range(n//2,p-1):
            # b distinct nonzero absolute values, with or without zero
            for origin in [0,1]:
                twins=n-b-origin
                if not 0<=twins<=b:continue
                X=list(range(1,b+1))+list(range(-twins,0))+([0] if origin else [])
                missing=list(range(-b,-twins))+([] if origin else [0])
                base=monic(missing)
                for h in range(p-1-b):
                    V=mult(base,([1,0]*h)+[1])
                    checks+=screen(X,p,V)
                    count+=1;zero+=origin
    print('odd multiples',count,'with origin',zero,'off-diagonal tests',checks)

