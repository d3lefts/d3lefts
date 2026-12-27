#!/usr/bin/env python3
"""Independent finite identity checks; not proof of the analytic operator bound."""
from itertools import combinations, product
from functools import lru_cache
from random import Random
from collections import Counter

def subsets(s):
    return [tuple(c) for k in range(len(s)+1) for c in combinations(s,k)]
def xor(rows, s):
    a=0
    for j in s:a^=rows[j]
    return a
def rank(rows,s):
    piv={}
    for j in s:
        x=rows[j]
        while x:
            b=x.bit_length()-1
            if b in piv:x^=piv[b]
            else:piv[b]=x;break
    return len(piv)
def pure(factors):
    v=1; n=1
    for a in factors:
        v=(v if a&1 else 0)^((v<<n) if a&2 else 0);n*=2
    return v
def audit(rows, facs):
    n=len(rows); full=tuple(range(n)); ss=subsets(full); sset={s:set(s) for s in ss}
    @lru_cache(None)
    def red(s):
        # Independent implementation: exhaustive minimum size then lexicographic support,
        # not greedy circuit removal. This choice factors over direct sums.
        f=xor(rows,s)
        return next(t for t in subsets(s) if xor(rows,t)==f)
    @lru_cache(None)
    def split(s):
        if len(s)<2:return None
        r=rank(rows,s)
        for a in subsets(s):
            if not a or a==s or s[0] not in a:continue
            b=tuple(sorted(sset[s]-sset[a]))
            if rank(rows,a)+rank(rows,b)==r:return a,b
        return None
    @lru_cache(None)
    def mob(s):
        # Coefficient table of x_U times the local Mobius symbol.
        c=Counter()
        for t in subsets(s):
            a=tuple(sorted(sset[t]^sset[red(t)]))
            c[a]+=(-1)**(len(s)-len(t))
        return {a:v for a,v in c.items() if v}
    @lru_cache(None)
    def multiply(a,b):
        c=Counter()
        for u,v in a:
            for w,z in b:
                c[tuple(sorted(sset[u]^sset[w]))]+=v*z
        return tuple(sorted((a,b) for a,b in c.items() if b))
    @lru_cache(None)
    def reconstructed(s):
        c=Counter()
        for t in subsets(s):c.update(mob(t))
        return {a:v for a,v in c.items() if v}
    @lru_cache(None)
    def ell(s):
        if not s:return {}
        c=Counter(mob(s))
        for b in subsets(s):
            if not b or b==s or s[0] not in b:continue
            rest=tuple(sorted(sset[s]-sset[b]))
            for a,v in multiply(tuple(sorted(ell(b).items())),tuple(sorted(mob(rest).items()))):c[a]-=v
        return {a:v for a,v in c.items() if v}
    @lru_cache(None)
    def exp_connected(s):
        if not s:return {():1}
        c=Counter()
        for b in subsets(s):
            if not b or s[0] not in b or split(b):continue
            rest=tuple(sorted(sset[s]-sset[b]))
            for a,v in multiply(tuple(sorted(ell(b).items())),tuple(sorted(exp_connected(rest).items()))):c[a]+=v
        return {a:v for a,v in c.items() if v}
    count=Counter()
    for s in ss:
        r=red(s); assert rank(rows,r)==len(r) and xor(rows,r)==xor(rows,s);count['primitive_reductions']+=1
        assert reconstructed(s)=={tuple(sorted(sset[s]^sset[r])):1};count['mobius_reconstruction']+=1
        p=split(s)
        if p:
            a,b=p
            assert set(red(s))==set(red(a))|set(red(b))
            assert tuple(sorted(mob(s).items()))==multiply(tuple(sorted(mob(a).items())),tuple(sorted(mob(b).items())))
            count['direct_sum_factorizations']+=1
        elif len(s)>1:
            varying=sum(len({facs[i][j] for i in s})>1 for j in range(len(facs[0])))
            assert varying<=rank(rows,s)-1<=len(s)-2;count['connected_localizations']+=1
        if p or len(s) in (1,2):assert not ell(s)
        assert exp_connected(s)==mob(s);count['connected_log_reconstructions']+=1
        if len(s) in (1,2):assert not mob(s)
        for a in mob(s):assert xor(rows,a)==0 and set(a)<=set(s)
        count['symbol_code_and_support']+=1
    return count

def main():
    rng=Random(20261130); total=Counter();families=0
    for L in (1,2,3,4):
        pool=list(product((1,2,3),repeat=L))
        for _ in range(10):
            fs=sorted(rng.sample(pool,min(len(pool),rng.randint(5,9))))
            total.update(audit([pure(f) for f in fs],fs));families+=1
    # Distant disjoint triples: tests multiplicativity beyond isolated circuits.
    fs=[(i,1,1,1) for i in (1,2,3)]+[(i,2,2,2) for i in (1,2,3)]
    total.update(audit([pure(f) for f in fs],fs));families+=1
    print('families',families);print(dict(total));print('PASS')
if __name__=='__main__':main()
