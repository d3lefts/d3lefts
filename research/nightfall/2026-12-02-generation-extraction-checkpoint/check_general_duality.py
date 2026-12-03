"""Exact finite falsification checks; no Lean or independent-review claim."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import random

def check(n,weights,values):
    X=list(product((0,1),repeat=n)); M=len(X)
    p=[F(w,sum(weights)) for w in weights]; f=list(map(F,values))
    full=tuple(i for i in range(M) if p[i]); checks=0
    def mass(s): return sum((p[i] for i in s),F(0))
    def mean(s): return sum((p[i]*f[i] for i in s),F(0))/mass(s) if s else F(0)
    def risk(s): return sum((p[i]*(f[i]-mean(s))**2 for i in s),F(0))
    def split(s,j): return tuple(tuple(i for i in s if X[i][j]==a) for a in (0,1))
    @lru_cache(None)
    def dp(s,q):
        if not s or not q:return risk(s)
        return min([risk(s)]+[sum(dp(c,q-1) for c in split(s,j)) for j in range(n)])
    @lru_cache(None)
    def partitions(s,q):
        if not s:return frozenset([()])
        out={(s,)}
        if q:
            for j in range(n):
                a,b=split(s,j)
                for l,r in product(partitions(a,q-1),partitions(b,q-1)):
                    out.add(tuple(sorted(l+r)))
        return frozenset(out)
    mu=mean(full); v=risk(full)
    for q in range(n+1):
        opt=dp(full,q)
        for part in partitions(full,q):
            r=sum(risk(s) for s in part); gain=sum(mass(s)*(mean(s)-mu)**2 for s in part)
            assert r+gain==v and r>=opt
            if 0<mu<1:
                # direct Pearson divergence between joint (Bernoulli latent, leaf) and product
                chi=F(0)
                for s in part:
                    for z in (0,1):
                        m=mean(s) if z else 1-mean(s); base=mu if z else 1-mu
                        chi+=mass(s)*(m-base)**2/base
                assert mu*(1-mu)*chi==gain
            checks+=1
        assert min(sum(risk(s) for s in part) for part in partitions(full,q))==opt
    return checks

def main():
    rng=random.Random(20261202); count=0; cases=0
    for n in range(1,4):
        for _ in range(100):
            w=[rng.randrange(5) for _ in range(2**n)]; w[0]+=1
            f=[F(rng.randrange(5),4) for _ in w]
            count+=check(n,w,f);cases+=1
    # Exact generation dual certificates: cyclic intervals, uniform and skew diagonal.
    gen=0
    for n in range(1,33):
        for b in range(1,n+1):
            p=[F(1,n)]*n;q=p; neigh=[[(i+j)%n for j in range(b)] for i in range(n)]
            a=[sum(q[z] for z in row) for row in neigh];y=[1/x for x in a]
            assert all(sum(p[i]*y[i] for i in range(n) if z in neigh[i])==1 for z in range(n))
            assert all(sum(q[z]/a[i] for z in row)==1 for i,row in enumerate(neigh));gen+=1
    p=[F(3,4),F(1,4)];q=p;y=[1/x for x in p]
    assert all(x*z==1 for x,z in zip(p,y));gen+=1
    print({'source_task_cases':cases,'partition_checks':count,'generation_primal_dual_certificates':gen,'status':'PASS'})
if __name__=='__main__':main()
