"""Mask and sparse linear-factor checks. Only standard Python is used."""
from itertools import combinations
from fractions import Fraction
from math import floor
from functools import lru_cache
def paint(seq,marks):
    # Build disjoint masks by scanning from center towards each end.
    q=len(marks)//2
    S=[set() for _ in range(q)]
    for L,W in ((seq,marks),(seq[::-1],marks[::-1])):
        B=[L.index(a) for a in W[:q]]
        for t in range(B[-1],-1,-1):
            needed={i for i in range(q) if B[i]>=t}
            nextpts=set(L[t+1:t+len(needed)])
            miss=[i for i in needed if nextpts.isdisjoint(S[i])]
            assert len(miss)==1
            S[miss[0]].add(L[t])
    return S

def valid(p,M,S,K):
    used=set()
    for i,(mask,k) in enumerate(zip(S,K)):
        a,b=M[i],M[-1-i]
        assert {a,b}<=mask and used.isdisjoint(mask)
        used.update(mask)
        for j in range(p-k+1):
            if j<=a or j>b:
                assert not mask.isdisjoint(range(j,j+k))
    if len(M)%2:assert M[len(M)//2] not in used

def sparse(p,M,k):
    s=len(M);q=s//2
    assert s%2 and q<k<=p
    free=[i for i in range(p) if i not in M]
    classes=sorted((sum(i%k==a for i in free),a) for a in range(k) if a!=M[q]%k)
    R=set(t[1] for t in classes[:q])
    B=[i for i in range(p) if (i in M and i!=M[q]) or i%k in R]
    assert len(B)<=2*q+q*(p-s)//(k-1)
    assert all(len(set(B)&set(range(i,i+k)))>=q for i in range(p-k+1))
    S=paint(B,M)
    valid(p,M,S,[k]*q)
    return B
def kernel(p,B,target,X):
    # Produce a sum of readings with each summand supported on <= |B|+1.
    U=[[Fraction(t**i) for t in X]+[Fraction(i==target)] for i in B+[i for i in range(p) if i not in B]]
    n=len(X); P=[]
    for j in range(p):
        k=next(k for k in range(n) if k not in P and U[j][k])
        P.append(k)
        U[j]=[x/U[j][k] for x in U[j]]
        for i in range(p):
            if i!=j and U[i][k]:
                U[i]=[x-U[i][k]*y for x,y in zip(U[i],U[j])]
        if j+1==len(B):A=[row[:] for row in U[:j+1]]
    answers=[Fraction(0)]*p
    for j in range(len(B),p):
        coeff={P[j]:U[j][-1]}
        for i in range(len(B)):coeff[P[i]]=-A[i][P[j]]*U[j][-1]
        assert len(coeff)<=len(B)+1
        linear=[sum(v*X[h]**i for h,v in coeff.items()) for i in range(p)]
        assert all(not linear[i] for i in B)
        answers=[a+b for a,b in zip(answers,linear)]
    assert answers==[int(i==target) for i in range(p)]

@lru_cache(None)
def bound(p,s):
    if s<5:return [0,0,p,p+3,2*p+3][s]
    q=s//2
    value=(s-q)*p+sum(min(q,p-s+i) for i in range(1,q+1))
    if s%2:
        for k in range(q+1,p+1):
            value=min(value,q*(p+k)+2*q+q*(p-s)//(k-1)+1)
    return value
def order(p,r):
    best=0
    for m in range(1,r+1):
        s,z=divmod(m+r,m)
        if s+(z>0)>p:continue
        cost=(m-z)*bound(p,s)+(z*bound(p,s+1) if z else 0)
        if s==2:cost-=((m-z)//2)*(p-2)
        assert cost<=(3*p+4)*r//4
        best=max(best,cost)
    return best
if __name__=='__main__':
    D=F=H=0
    for p in range(5,12):
        for s in range(5,p+1):
            q=s//2
            for M in combinations(range(p),s):
                S=paint(list(range(p)),M)
                K=[min(q,p-s+i+1) for i in range(q)]
                for i,k in enumerate(K):
                    if k<q:S[i]={M[i],M[-i-1]}
                valid(p,M,S,K)
                D+=1
                if s%2:
                    for k in range(q+1,p+1):
                        B=sparse(p,M,k)
                        F+=1
                        if p<=8:
                            X=[(j+1)//2*(-1)**j for j in range(p)]
                            kernel(p,B,M[q],X)
                            H+=1
    print('dense masks',D,'sparse masks',F,'sparse kernels (exact rationals)',H)
    for p in (5,6,7,8,10,20,50,100,1000):
        print('p',p,'orders 3 through 9', [order(p,r) for r in range(3,10)])
    assert order(100,4)==246

