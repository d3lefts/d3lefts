from itertools import product
from fractions import Fraction
from math import prod

def subs(n):
    V={frozenset([0])}; todo=list(V)
    while todo:
        K=todo.pop()
        for x in range(1<<n):
            if x in K: continue
            J=K|frozenset(k^x for k in K)
            if J not in V: V.add(J); todo.append(J)
    return V

def span(S):
    D={0}
    for x in S: D|={d^x for d in D}
    return D

def par(x): return x.bit_count()%2

def allparts(n):
    if not n: yield ();return
    for P in allparts(n-1):
        yield P+(1<<(n-1),)
        for i,b in enumerate(P): yield P[:i]+(b|(1<<(n-1)),)+P[i+1:]

count=0; induced=0; local=0; cuts=0
for n in range(1,5):
    for K in subs(n):
        for P in allparts(n):
            S=[{k for k in K if k&~b==0} for b in P]
            D=span(set().union(*S))
            for h in range(1<<n):
                K1={k for k in K if not par(k&h)}
                S1=[s&K1 for s in S]
                D1=span(set().union(*S1))
                im=lambda J:{par(k&h) for k in J}
                L=Fraction(prod(len(im(s)) for s in S),len(im(D)))
                old=Fraction(len(K),len(D)); new=Fraction(len(K1),len(D1))
                assert old/new==Fraction(len(im(K)),len(im(D)))/L
                assert Fraction(len(D&K1),len(D1))==L
                if new>old: induced+=1
                if sum(bool(b&h) for b in P)<=1:
                    assert L==1 and new<=old;local+=1
                if len(P)==2:
                    a,b=P; rows={x&a:frozenset(y&b for y in K if y&a==x&a) for x in K}
                    rowsets=set(rows.values()); assert len(rowsets)==old
                    assert all(not (r&s) for r in rowsets for s in rowsets if r!=s)
                    assert len({len(r) for r in rowsets})==1
                    cuts+=1
                count+=1
assert (count,induced,local,cuts)==(16764,1376,8109,7908)
print(f'partition_cases={count} induced={induced} local={local} cut_checks={cuts}')
count=0
for n in range(1,5):
    for K in subs(n):
        for k in range(1,n+1):
            S=[{x for x in K if x&~b==0} for b in range(1<<n) if b.bit_count()<=k]
            V=span(set().union(*S))
            for h in range(1<<n):
                K1={x for x in K if not par(x&h)}
                V1=span(set().union(*(s&K1 for s in S)))
                im=lambda J:{par(x&h) for x in J}
                assert Fraction(len(K),len(V))/Fraction(len(K1),len(V1))==Fraction(len(im(K)),len(im(V)))/Fraction(len(V&K1),len(V1))
                count+=1
assert count==4716
print(f'overlap_cases={count}')
