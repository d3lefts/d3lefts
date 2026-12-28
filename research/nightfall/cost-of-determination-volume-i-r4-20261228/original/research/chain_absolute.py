"""Reconstruct blocks directly from rational sums. Backwards elimination
using omissions rather than purchases. No maximization across different
vectors. Every selected row family has its own absolute signature.
"""
from collections import Counter
from itertools import combinations,product
from math import comb,inf
P=[0,49,75,83,98,101,117,119,121,159,269]
E=[{i,j,k}for i,j,k in combinations(range(11),3) if P[i]+P[k]==2*P[j]]
def subsets(s):
    return [set(v) for k in range(len(s)+1) for v in combinations(sorted(s),k)]
L,R=subsets({0,10}),subsets({5,7})
priv=subsets(set(range(11))-{0,10,5,7})
def replay(q,n):
    # Charge outgoing omissions now. Incoming omissions are charged to the earlier block.
    masks=[]
    for l,r in product(L,R):
        bins={}
        for p in priv:
            u=p|l|r
            bad=sum(2**i for i,e in enumerate(E) if len(u&e)>3-q)
            bins[bad]=max(bins.get(bad,-1),len(p|r))
        masks.append(list(bins.items()))
    tally=Counter()
    for kept in range(512):
        mat=tuple(max((z for b,z in cell if not b&kept),default=-inf) for cell in masks)
        tally[mat,kept.bit_count()]+=1
    ways={(0,0,0,0): (0,1)}
    def put(A,v,h,t):
        if v not in A or h<A[v][0]: A[v]=h,t
        elif A[v][0]==h:A[v]=h,t+A[v][1]
    for m in range(1,n+1):
        new={}
        for (A,k),num in tally.items():
            for u,(cost,w) in ways.items():
                v=tuple(max(A[i]+u[0],A[i+1]+u[1],A[i+2]+u[2],A[i+3]+u[3]) for i in (0,4,8,12))
                put(new,v,k+cost,num*w)
        ways=new
        final={}
        for v,(cost,count) in ways.items():
            for keep in [0,1]:
                best=max(v[i]+len(l)+z for i,l in enumerate(L)for z in range(2)if not keep or len(l)+z<=3-q)
                put(final,best,cost+keep,count)
        loss=min(final)
        ans=9*m+3-loss,*final[loss]
        a,b=divmod(m,3)
        assert ans==[(4*m+1,9*m+1,1),(2+6*m+a,1+5*m+5*a,4**a*comb(2*a+b,b)),(9*m+3,4*m+1,[1,11,199,3507,61902][min(m,4)])][q-1]
        print(q,m,*ans)
for q,k in [(1,4),(2,6),(3,4)]: replay(q,k)
