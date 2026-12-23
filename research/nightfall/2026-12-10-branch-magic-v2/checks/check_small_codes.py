# Extracted verbatim from research/nightfall/2026-12-09-branch-magic/manuscript/verify_all.py (commit 1579c20).
"""Exact small-code and Reed--Muller endpoints. No floating-point arithmetic."""
from itertools import combinations
from functools import reduce
from operator import xor

def sumxor(xs): return reduce(xor,xs,0)
def rank(xs):
    basis={}
    for x in xs:
        while x:
            p=x.bit_length()-1
            if p in basis:x^=basis[p]
            else:basis[p]=x;break
    return len(basis)
def costs(rows,n):
    r=len(rows); m=1<<r
    assert rank(rows)==r
    words=[sumxor(rows[i] for i in range(r) if g>>i&1) for g in range(m)]
    cols=[sum(((row>>j)&1)<<i for i,row in enumerate(rows)) for j in range(n)]
    hD=0
    if n>r:
        ds=[]
        for k in range(1,n+1):
            ds.extend(sum(1<<i for i in S) for S in combinations(range(n),k) if sumxor(cols[i] for i in S)==0)
            if rank(ds)==n-r:hD=k;break
    s=[]
    for g,c in enumerate(words):
        d=[n+1]*m;d[0]=0
        for j,a in enumerate(cols):
            w=0 if c>>j&1 else 1
            d=[min(d[u],d[u^a]+w) for u in range(m)]
        s.append([z+c.bit_count() for z in d])
    eta=list(map(max,s))
    hEta=next(k for k in range(n+1) if rank(g for g in range(1,m) if eta[g]<=k)==r)
    return s,hD,hEta,words

def qcl(s,r):
    pairs=list(combinations(range(r),2))+[(i,i) for i in range(r)]
    m=1<<r; n=max(map(max,s)); result=0
    for b in range(1<<len(pairs)):
        a=[0]*r
        for t,(i,j) in enumerate(pairs):
            if b>>t&1:a[i]|=1<<j;a[j]|=1<<i
        values=[0]*m
        for g in range(1,m):
            bit=g&-g;values[g]=values[g^bit]^a[bit.bit_length()-1]
        k=next(k for k in range(n+1) if rank(g for g in range(1,m) if s[g][values[g]]<=k)==r)
        result=max(result,k)
    return result

def rows_from_cols(cols,r): return [sum(((a>>i)&1)<<j for j,a in enumerate(cols)) for i in range(r)]
H=[0b1011<<i for i in range(4)]
D=[x for x in range(128) if all((x&h).bit_count()%2==0 for h in H)]
basis=[]
for x in D:
    if rank(basis+[x])>len(basis):basis.append(x)
rows_tensor=rows_from_cols([sum(((a>>i)&1)*((b>>j)&1)<<(2*i+j) for i in range(2) for j in range(2)) for a in [1,2,3] for b in [1,2,3]],4)
for name,rows,n,target in [('even',[0b011,0b101],3,(3,2,2)),('Hamming',H,7,(4,4,4)),('simplex',basis,7,(3,4,4)),('tensor-square',rows_tensor,9,(3,4,4))]:
    s,hd,he,_=costs(rows,n); q=qcl(s,len(rows)); assert (hd,q,he)==target,(name,hd,q,he,target)
    print(name,'hD QCl hEta',hd,q,he,'PASS')
for m in [3,4,5]:
    n=1<<m;r=m+1; rows=rows_from_cols([p|(1<<m) for p in range(n)],r)
    s,hd,he,words=costs(rows,n);target=n//2+1
    assert hd==4 and he==target
    beta=lambda g: ((1<<m) if g&1 else 0)^((g>>m)&1)
    assert min(s[g][beta(g)] for g in range(1<<r) if g&1)==target
    assert min(c.bit_count() for c in words if c)==n//2
    print('RM(1,%d)'%m, 'hD',hd,'hEta',he,'quadratic witness',target,'PASS')
