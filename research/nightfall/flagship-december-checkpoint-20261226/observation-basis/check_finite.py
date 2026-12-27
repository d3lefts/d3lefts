#!/usr/bin/env python3
"""Finite serial records. Compare exact BFS on maps with an independent pair criterion."""
from itertools import product, combinations, combinations_with_replacement
from math import comb
from collections import Counter

def after(a,b):
    return tuple(a[i] for i in b)
def closure(n,alphabet):
    todo=[tuple(range(n))]
    reached=set(todo)
    while todo:
        h=todo.pop()
        for g in alphabet:
            t=after(g,h)
            if t not in reached:
                reached.add(t)
                todo.append(t)
    return reached

def kernel(f):
    return tuple(i==j for i,j in combinations(f,2))

def direct(n):
    maps=list(product(range(n),repeat=n))
    obs=list(map(kernel,maps))
    all_count=len(set(obs))
    acc={g:obs[i] for i,g in enumerate(maps)}
    answer={}
    hist=Counter()
    for a,b in combinations_with_replacement(maps,2):
        # No pruning based on ranks, collisions or permutations
        found=closure(n,(a,b))
        num=len({acc[h] for h in found})
        hist[num]+=1
        answer[(a,b)]=num==all_count
    print('BFS',n,'symbols',len(answer),'pairs with repetition', all_count,'partitions','hist',sorted(hist.items()))
    return answer

def orbit_prediction(n,alphabet):
    # Pull deficient pairs backwards along supplied permutations
    need=set(combinations(range(n),2))
    hit={p for g in alphabet if len(set(g))==n-1 for p in need if g[p[0]]==g[p[1]]}
    while True:
        keep={p for p in need for g in alphabet if len(set(g))==n and tuple(sorted(g[i] for i in p)) in hit}
        if keep<=hit:return hit==need
        hit.update(keep)

def standard(n):
    X=tuple(range(n))
    c=X[1:]+(0,)
    t=(1,0)+X[2:]
    e=X[:-1]+(n-2,)
    return X,c,t,e
def spare(n):
    x,c,t,e=standard(n)
    A=tuple(range(1,n+1))+(0,)
    B=t+(1,)
    def trace(word):
        z=x
        for g in word:z=after(g,z)
        return z
    assert trace([B])==t
    assert trace([B,B])==x
    assert trace([A,B,B])==c
    assert trace([A,A,B,B]+[A,B,B]*(n-2))==e
    return A,B
def counts():
    for n in range(1,5):
        result=direct(n)
        assert len(result)==comb(n**n+1,2)
        assert all(orbit_prediction(n,w)==v for w,v in result.items())
        yes=sum(result.values())
        assert bool(yes)==(n<=3)
        assert any(v and w[0]==w[1] for w,v in result.items())==(n<=2)
        print('PASS all predictions for',n,'universal pairs',yes)
    for n in range(2,7):
        x,c,t,e=standard(n)
        one=closure(n,(c,t,e))
        assert len(one)==n**n
        A,B=spare(n)
        two=closure(n+1,(A,B))
        clean={w[:n] for w in two if n not in w[:n]}
        assert clean==one
        print('PASS clean returns',n,'inputs',len(clean),'maps')
    for n in list(range(2,101))+[512]:
        spare(n)
    print('PASS spare-symbol compiler on 2 through 100 and 512 inputs')
if __name__=='__main__':counts()

