"""Exact finite falsification; no theorem or priority certificate."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations
from random import Random
import json, hashlib

def submasks(s):
    t=s
    while t:
        yield t
        t=(t-1)&s
    yield 0

def parts(s):
    if not s:
        yield (); return
    b=s&-s
    for t in submasks(s^b):
        for p in parts(s^(t|b)):
            yield (t|b,)+p

def rank(vs):
    basis={}
    for v in vs:
        while v:
            k=v.bit_length()-1
            if k in basis: v^=basis[k]
            else: basis[k]=v; break
    return len(basis)

def tensor(vs,q):
    x=1; dim=1
    for v in vs:
        x=sum(x<<(j*dim) for j in range(q) if v>>j&1); dim*=q
    return x

def check(rows,q,counts):
    n=len(rows); full=(1<<n)-1
    labels=[tensor(r,q) for r in rows]
    assert len(set(labels))==n
    @lru_cache(None)
    def ix(s): return tuple(i for i in range(n) if s>>i&1)
    @lru_cache(None)
    def rk(s): return rank(labels[i] for i in ix(s))
    @lru_cache(None)
    def freq(s):
        a=0
        for i in ix(s): a^=labels[i]
        return a
    @lru_cache(None)
    def ind(s): return rk(s)==s.bit_count()
    @lru_cache(None)
    def w(s): return sum((-1)**((s^t).bit_count()) for t in submasks(s) if ind(t))
    @lru_cache(None)
    def ell(s):
        # Log via distinguished-block moment/cumulant recurrence, not formula for log powers.
        if not s: return 0
        b=s&-s
        return w(s)-sum(ell(t)*w(s^t) for t in submasks(s) if t!=s and t&b)
    @lru_cache(None)
    def conn(s):
        if s.bit_count()<2:return False
        r=rk(s)
        return all(rk(t)+rk(s^t)>r for t in submasks(s) if t and t!=s)
    @lru_cache(None)
    def circuit(s):
        return bool(s) and freq(s)==0 and rk(s)==s.bit_count()-1
    @lru_cache(None)
    def chosen(s):return min(t for t in submasks(s) if circuit(t))
    @lru_cache(None)
    def clusters(s):
        # Independently enumerate unordered partitions using the smallest remaining bit.
        if not s:return ((),)
        b=s&-s
        return tuple((t,)+p for t in submasks(s) if t&b and ell(t) for p in clusters(s^t))
    @lru_cache(None)
    def weight(p):
        a=1
        for t in p:a*=ell(t)
        return a
    @lru_cache(None)
    def delete(s):
        res=defaultdict(F)
        for t in submasks(s):
            if not t:continue
            for p in clusters(t):
                for u in p:res[s^chosen(u)]-=F(weight(p),len(p))
        return {k:v for k,v in res.items() if v}
    @lru_cache(None)
    def extension(s):
        if ind(s): return {s:F(1)}
        res=defaultdict(F)
        for t,c in delete(s).items():
            for z,a in extension(t).items():res[z]+=c*a
        return {z:a for z,a in res.items() if a}
    for s in range(full+1):
        if s:
            # Independent logarithm coefficients from unordered set partitions.
            from math import factorial
            logdirect=sum((-1)**(len(p)-1)*factorial(len(p)-1)*prod(w(t) for t in p) for p in parts(s)) if s.bit_count()<=8 else ell(s)
            if s.bit_count()<=8:
                assert logdirect==ell(s);counts['log_partition']+=1
            if ell(s):assert s.bit_count()>=3 and conn(s)
            counts['log_connected']+=1
            if conn(s):
                size=s.bit_count(); L=len(rows[0]);vary=sum(len({rows[i][j] for i in ix(s)})>1 for j in range(L))
                assert vary<=rk(s)-1<=size-2
                prefix=[rank(tensor(rows[i][:j],q) for i in ix(s)) for j in range(L+1)]
                assert all(prefix[j+1]-prefix[j]>=int(len({rows[i][j] for i in ix(s)})>1) for j in range(L))
                counts['prefix_rank']+=1
        assert sum(w(t) for t in submasks(s))==int(ind(s));counts['mobius_selector']+=1
        assert sum(weight(p) for p in clusters(s))==w(s);counts['cluster_exp']+=1
        ds=delete(s)
        assert all(t.bit_count()<=s.bit_count()-3 and freq(t)==freq(s) for t in ds)
        assert sum(ds.values())==int(not ind(s));counts['deletion']+=1
        e=extension(s)
        assert all(ind(t) and freq(t)==freq(s) for t in e) and sum(e.values())==1
        counts['primitive_extension']+=1

def prod(xs):
    x=1
    for y in xs:x*=y
    return x

def signed_kernel(counts,rng):
    for n in range(2,9):
        for _ in range(30):
            A=[]
            for i in range(n):
                row=[F(rng.randrange(-9,10),rng.randrange(1,6)) for j in range(n-1)]
                A.append(row+[-sum(row)])
            a=max(sum(map(abs,row)) for row in A)
            if not a:continue
            for row in A:
                m=sum(max(0,x) for x in row); b=a/2
                pp=[(max(0,x)+(b-m)/n)/b for x in row]
                pm=[(max(0,-x)+(b-m)/n)/b for x in row]
                assert min(pp+pm)>=0 and sum(pp)==sum(pm)==1
                assert [b*(p-m) for p,m in zip(pp,pm)]==row
                counts['signed_kernel_rows']+=1

def color_check(counts):
    for sizes in [(3,3),(3,4),(4,3),(3,3,3),(3,3,4)]:
        k=len(sizes);s=sum(sizes);target=tuple(i for i,t in enumerate(sizes) for _ in range(t))
        hits=sum(c==target for c in product(range(k),repeat=s))
        assert F(hits,k**s)*k**s==1
        counts['color_assignments']+=k**s

def main():
    rng=Random(20261129); counts=Counter()
    for q,L in [(2,1),(2,2),(2,3),(2,4),(3,1),(3,2)]:
        allrows=list(product(range(1,1<<q),repeat=L))
        cases=[allrows] if len(allrows)<=9 else [sorted(rng.sample(allrows,8)) for _ in range(12)]
        if q==2 and L>=3:
            # Include two disjoint line circuits and intersecting circuits, not merely random generic rows.
            cases += [[(a,b)+tuple(tail) for a in range(1,4) for b in range(1,4)] for tail in [tuple([1]*(L-2)),tuple([2]*(L-2))]]
            cases += [[(a,)+tuple(tail) for tail in [tuple([1]*(L-1)),tuple([2]*(L-1)),tuple([3]*(L-1))] for a in range(1,4)]]
        for rows in cases:check(rows,q,counts);counts['row_families']+=1
    signed_kernel(counts,rng);color_check(counts)
    print(json.dumps(dict(counts),sort_keys=True));print('PASS',hashlib.sha256(open(__file__,'rb').read()).hexdigest())
if __name__=='__main__': main()
