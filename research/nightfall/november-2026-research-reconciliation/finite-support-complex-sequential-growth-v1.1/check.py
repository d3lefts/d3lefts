#!/usr/bin/env python3
"""Exact finite checks for finite-support complex sequential growth.
No floating-point assertions. Complex integers are pairs; moduli are enclosed
by rational intervals. These checks test lemmas, not the asymptotic proof.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt
from collections import defaultdict, Counter
from hashlib import sha256

def C(n,k): return comb(n,k) if 0<=k<=n else 0

def downclosure(P, S):
    out=S
    for v in range(len(P)):
        if S>>v&1: out |= P[v]
    return out

def grow(P):
    return [P+(s,) for s in range(1<<len(P)) if downclosure(P,s)==s]

def all_growth(n):
    rows=[()]
    for _ in range(n): rows=[Q for P in rows for Q in grow(P)]
    return set(rows)

def all_edges(n):
    # Independent enumeration: all forward relation masks, filter transitivity.
    e=list(combinations(range(n),2)); result=set()
    for bits in range(1<<len(e)):
        P=[0]*n
        for k,(i,j) in enumerate(e):
            if bits>>k&1: P[j]|=1<<i
        if all(not(P[k]>>j&1) or P[j]&~P[k]==0
               for k in range(n) for j in range(k)):
            result.add(tuple(P))
    return result

def maxima(P,s):
    return sum(1 for i in range(len(P)) if s>>i&1 and
               not any(s>>j&1 and P[j]>>i&1 for j in range(i+1,len(P))))

def data(P,r):
    # Method A: ideal and maximal-element combinatorial formula.
    ideals={s:[C(s.bit_count()-maxima(P,s),j-maxima(P,s)) for j in range(r+1)]
            for s in range(1<<len(P)) if downclosure(P,s)==s}
    # Method B: direct grouping of every subset; closure through iterative edge reachability.
    counts=defaultdict(lambda:[0]*(r+1))
    for j in range(min(r,len(P))+1):
        for ss in combinations(range(len(P)),j):
            S=set(ss)
            todo=list(ss)
            while todo:
                v=todo.pop()
                for u in range(v):
                    if (P[v]>>u)&1 and u not in S: S.add(u);todo.append(u)
            counts[sum(1<<i for i in S)][j]+=1
    assert all(row==counts[s] for s,row in ideals.items())
    assert all(sum(row[j] for row in ideals.values())==C(len(P),j) for j in range(r+1))
    return ideals

SCALE=10**12

def mod_interval(z):
    x,y=z; x=F(x);y=F(y); q=x*x+y*y
    a=isqrt(q.numerator*SCALE*SCALE//q.denominator)
    lo=F(a,SCALE)
    return lo,lo if lo*lo==q else F(a+1,SCALE)

def norm1(z): return abs(z[0])+abs(z[1])

def dot(t,row): return tuple(sum(t[j][i]*row[j] for j in range(len(t))) for i in range(2))

def gap_upper(z): return mod_interval(z)[1]-z[0]

def gap_lower(z): return mod_interval(z)[0]-z[0]

def check_model(P,t,ideals):
    n=len(P);r=len(t)-1;b=t[r-1];B=max(F(1),norm1(b));cut=r+2*r*B
    K=max(4*B*B*r,2*B*(cut+1))
    F_n=dot(t,[C(n,j) for j in range(r+1)])
    a={s:dot(t,row) for s,row in ideals.items()}
    assert tuple(sum(z[i] for z in a.values()) for i in range(2))==F_n
    for s,row in ideals.items():
        U,V=row[r],row[r-1]; p=s.bit_count()
        z=(U+b[0]*V,b[1]*V)
        assert gap_upper(z)<=K*F(V,1+p)
    remainder=2*sum(norm1(t[j])*C(n,j) for j in range(r-1))
    refined=K*sum(F(row[r-1],1+s.bit_count()) for s,row in ideals.items())+remainder
    actual=sum(gap_upper(z) for z in a.values())
    assert actual<=refined
    zsum=sum(F(1,1+p.bit_count()) for p in P)
    if r>=2:
        bound=F(C(n-1,r-2),r-1)*zsum if n else 0
        assert sum(F(row[r-1],1+s.bit_count()) for s,row in ideals.items())<=bound
    # Conditional total variation comparison via interval upper bound on numerator errors.
    if n>=r and F_n!=(0,0):
        err=sum(mod_interval((a[s][0]-row[r],a[s][1]))[1] for s,row in ideals.items())
        assert err<=sum(norm1(t[j])*C(n,j) for j in range(r))
    return len(ideals)

def check_signed_special(P):
    n=len(P); denom=1-F(n,2)+C(n,2);M=sum(s==0 for s in P)
    abs_rows=defaultdict(F)
    for Q in grow(P):
        s=Q[-1];p=s.bit_count();m=maxima(P,s)
        val=C(p-m,0-m)-F(C(p-m,1-m),2)+C(p-m,2-m)
        abs_rows[M+(s==0)]+=abs(val/denom)
    assert sum(abs_rows.values())==1+M/denom
    assert abs_rows[M]==1+F(M-1,denom)
    assert abs_rows[M+1]==1/denom

models=[[(1,0),(-F(1,2),0),(1,0)],[(1,0),(0,1),(1,0)],
        [(1,0),(-7,3),(1,0)],[(1,0),(4,-5),(1,0)],
        [(1,0),(-2,1),(0,7),(1,0)],[(1,0),(3,4),(-3,0),(1,0)],
        [(1,0),(0,0),(2,1),(-1,-3),(1,0)]]
counts=[]; nr=nt=0
for n in range(7):
    A=all_growth(n);B=all_edges(n);assert A==B;counts.append(len(A))
    for P in A:
        for r in (2,3,4):
            ideals=data(P,r)
            for t in models:
                if len(t)==r+1:
                    nr+=1;nt+=check_model(P,t,ideals)
        check_signed_special(P)
print('Natural poset counts 0..6:',counts)
print('Exact model/row checks:',nr,'; ideal-term checks:',nt)
# Independent finite recurrence for the signed example, compared with direct path enumeration.
P={0:F(1)}; dist={():F(1)}; last=F(1)
for n in range(1,81):
    k=n-1;d=1-F(k,2)+C(k,2);Q=defaultdict(F)
    for m,w in P.items():
        Q[m]+=w*(1+F(m-1,d));Q[m+1]+=w/d
    P=Q;total=sum(P.values());assert total>=last;last=total
    if n<=6:
        new={}
        for R,w in dist.items():
            for S in grow(R):
                s=S[-1];p=s.bit_count();m=maxima(R,s)
                v=C(p-m,-m)-F(C(p-m,1-m),2)+C(p-m,2-m)
                new[S]=w*abs(v/d)
        dist=new; check=defaultdict(F)
        for R,w in dist.items(): check[sum(s==0 for s in R)]+=w
        assert dict((k,v) for k,v in P.items() if v)==dict((k,v) for k,v in check.items() if v)
    if n in (2,4,6,10,20,40,80):
        a=total.numerator*10**9//total.denominator
        print(f'Signed adjacent-coupling example S_{n} in [{a}/1e9,{a+1}/1e9]')
# Exact exponent inequalities for the binary exploration proof, using simple
# inequalities e^.65 < 2, log 6 < 1.8, log 2 < .7, all provable by Taylor bounds.
# Use h=floor(log(j)/10), target delta=1/16. Verify exponent arithmetic from rational bounds.
assert F(65,100)/10 > F(1,16)
assert F(1,4)-F(18,10)/10>F(1,16)
assert F(1,2)-2*F(7,10)/10>F(1,16)
assert F(1,2)-F(7,10)/10>F(1,16)
# Rational Taylor certificates of the logarithm bounds used above.
def exp_lower(x,N=12):
    s=term=F(1)
    for k in range(1,N+1):term*=x/k;s+=term
    return s,term
s,t=exp_lower(F(65,100));assert s+t*F(65,100)/13/(1-F(65,100)/14)<2
assert exp_lower(F(7,10))[0]>2
assert exp_lower(F(18,10))[0]>6
print('All exact checks passed. No asymptotic proof or independent review claimed by this script.')
