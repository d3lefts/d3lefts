"""Validate both scans on easy and late-stopping cases.
Each block is a tuple of integers, zero is the charged answer.
"""
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from random import Random
from collections import Counter
root=Path(__file__).resolve().parents[1]/'certificates'

def compile_scan(n,facets):
    adj={v:set() for v in range(n)}
    for f in facets:
        for i in f:adj[i].update(set(f)-{i})
    tree=[0]
    parent={}
    for j in tree:
        for i in sorted(adj[j]):
            if i not in tree:
                parent[i]=j
                tree.append(i)
    order=tree[::-1]
    assert len(order)==n and order[-1] in adj[order[-2]]
    @lru_cache(None)
    def extend(i,j):
        return next(k for k,f in enumerate(facets) if i in f and j in f)
    def scan(x,t,exact):
        count=0
        d={}
        def inspect(i):
            nonlocal count
            if exact:
                a=x[i][:t[i]]
                z=a.count(0)
                count+=z
                d[i]=len(a)-z
            else:
                z=0
                for val in x[i]:
                    z+=int(val==0)
                    if z==t[i]:break
                count+=z
                d[i]=int(z<t[i])
            return d[i]>0
        for j,v in enumerate(order[:-2]):
            if not inspect(v):continue
            w=parent[v]
            assert w in order[j+1:]
            for v2 in order[j+1:]:
                if v2!=w and inspect(v2):
                    for z in order:
                        if z not in d:inspect(z)
                    k,c=min(((k,max(d[i] for i in range(n) if i not in f))
                              for k,f in enumerate(facets)),key=lambda r:r[1])
                    return k,c,count,'full'
            return extend(v,w),0,count,'pair'
        return extend(order[-2],order[-1]),0,count,'tail'
    return scan

def suite(n,F):
    facets=[{v-1 for v in face} for face in F]
    choices=[tuple(i for i in range(n) if i not in f) for f in facets]
    scan=compile_scan(n,facets)
    rnd=Random(402719+n)
    stats=Counter()
    def trial(t,u,x):
        values=[sum(a!=0 for a in row) for row in x]
        losses=[max(values[i] for i in e) for e in choices]
        val=min(losses)
        for exact in [False,True]:
            k,c,spent,event=scan(x,t,exact)
            assert spent<=sum(t)-2
            stats[('interval' if exact else 'threshold',event)]+=1
            if exact:
                assert c<=val<=losses[k]<=c+u
            else:
                assert (c==0)==(val<=u)
                if c==0:assert losses[k]<=u
    for u in (0,1,2):
        t=[1+(i%4) for i in range(n)]
        # Near the boundary an extra nonzero may precede or follow the retained prefix.
        for size in range(3):
            for pair in combinations(range(n),size):
                for front in (True,False):
                    x=[]
                    for i in range(n):
                        a=[1]*(u+(i in pair))+[0]*(t[i]-(i in pair))
                        x.append(a if front else a[::-1])
                    trial(t,u,x)
        for _ in range(160):
            x=[[rnd.randrange(3) for _ in range(t[i]+u)] for i in range(n)]
            trial(t,u,x)
    assert len(stats)==6
    print('PASS scans',n,'vertices',sum(stats.values())//2,'inputs',sorted(stats.items()))

if __name__=='__main__':
    assert __debug__
    suite(8,[tuple(map(int,s)) for s in (root/'facets.txt').read_text().split()])
    suite(52,[tuple(map(int,s.split())) for s in (root/'triangles52.txt').read_text().splitlines()])
