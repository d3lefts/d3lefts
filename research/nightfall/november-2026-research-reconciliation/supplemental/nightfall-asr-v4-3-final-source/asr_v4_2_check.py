"""Exact finite audit of the v4.2 structural-selection and graph-strength additions."""
from itertools import combinations
from fractions import Fraction
from collections import Counter
from math import gcd

def spaces(n):
    layer={frozenset({0})}; seen=set(layer)
    for _ in range(n):
        layer={D|frozenset(x^v for x in D) for D in layer for v in range(1,1<<n) if v not in D}
        seen |= layer
    return seen

counts=Counter()
for n in range(6):
    E=(1<<n)-1; sets=range(E+1); size=[a.bit_count() for a in sets]
    pq=[(p,q) for p in range(1,n+3) for q in range(1,n+2) if gcd(p,q)==1]
    for D in spaces(n):
        counts['codes']+=1
        rank=[sum(v&a==v for v in D).bit_length()-1 for a in sets]
        for p,q in pq:
            score=[p*rank[a]-q*size[a] for a in sets]
            opt=[a for a in sets if score[a]==max(score)]
            least=E
            for a in opt: least &= a
            shifted=[-(n+1)*score[a]+size[a] for a in sets]
            assert [a for a in sets if shifted[a]==min(shifted)]==[least]
            counts['least tie-break']+=1
            for A in sets:
                residual=[J for J in sets if not J&A]
                H={J:p*(rank[A|J]-rank[A])-q*size[J] for J in residual}
                best=max(H.values()); greatest=0
                for J in residual:
                    if H[J]==best: greatest |= J
                # Independent exact closure check by explicit projected code words.
                closed=A|greatest; R={v&~closed for v in D}
                assert H[greatest]>=0
                for B in sets:
                    if B and not B&closed:
                        rr=sum(v&B==v for v in R).bit_length()-1
                        assert q*size[B]>p*rr
                shifted={J:-(n+1)*H[J]-size[J] for J in residual}
                assert [J for J in residual if shifted[J]==min(shifted.values())]==[greatest]
                counts['maximal tie-break and closure']+=1

def partitions(n):
    def rec(labels):
        if len(labels)==n:
            yield labels
        else:
            for k in range(max(labels)+2): yield from rec(labels+(k,))
    yield from rec((0,))

def components(n,edges):
    parents=list(range(n))
    def root(a):
        while parents[a]!=a: a=parents[a]
        return a
    for u,v in edges: parents[root(u)]=root(v)
    return len({root(v) for v in range(n)})

for n in range(2,6):
    all_edges=list(combinations(range(n),2)); P=list(partitions(n))
    for mask in range(1<<len(all_edges)):
        edges=[e for i,e in enumerate(all_edges) if mask>>i&1]
        if components(n,edges)!=1: continue
        counts['connected labelled graphs']+=1
        sigma=min(Fraction(sum(p[u]!=p[v] for u,v in edges),max(p)) for p in P if max(p))
        cuts={sum(1<<i for i,(u,v) in enumerate(edges) if (x>>u^x>>v)&1) for x in range(1<<n)}
        rho=Fraction(0)
        for A in range(1<<len(edges)):
            r=sum(c&A==c for c in cuts).bit_length()-1
            k=components(n,[e for i,e in enumerate(edges) if not A>>i&1])
            assert r==k-1
            if A: rho=max(rho,Fraction(r,A.bit_count()))
            counts['cut rank']+=1
        assert rho==1/sigma
        counts['strength identity']+=1
print(dict(counts))
