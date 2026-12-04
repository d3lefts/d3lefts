#!/usr/bin/env python3
"""Exact finite falsification checks; not a substitute for proof or non-author review."""
from itertools import product, combinations
from collections import Counter
from fractions import Fraction

def log2(x):
    assert x>0 and x & (x-1)==0
    return x.bit_length()-1

def span(vs):
    s={0}
    for v in vs: s |= {x^v for x in s}
    return frozenset(s)

def dual(C,n):
    return frozenset(v for v in range(1<<n) if all((v&c).bit_count()%2==0 for c in C))

def all_codes(n):
    level={frozenset({0})}; out=set(level)
    while level:
        nex={frozenset(set(C)|{c^v for c in C}) for C in level for v in range(1<<n) if v not in C}
        out|=nex; level=nex
    return out

def partitions(n):
    if n==0: yield (); return
    for p in partitions(n-1):
        b=1<<(n-1)
        yield p+(b,)
        for i in range(len(p)): yield p[:i]+(p[i]|b,)+p[i+1:]

def r(C,S): return log2(sum(c&~S==0 for c in C))
def projrank(C,S): return log2(len({c&S for c in C}))
def W(C,p): return log2(len(C))-sum(r(C,S) for S in p)
def kappa(C,S,E): return log2(len(C))-r(C,S)-r(C,E^S)
def a(C,k): return log2(len(span(c for c in C if c.bit_count()<=k)))
def bits(x): return [i for i in range(x.bit_length()) if (x>>i)&1]

def gf2rank(vs): # independent pivot reduction instead of explicit span
    piv={}
    for v in vs:
        while v:
            i=v.bit_length()-1
            if i in piv: v^=piv[i]
            else: piv[i]=v; break
    return len(piv)

def verify(n,C,full=True):
    E=(1<<n)-1; D=dual(C,n); dim=log2(len(C)); assert dual(D,n)==C
    assert gf2rank(C)==dim
    cut=part=causal=stabilizer=0
    for S in range(1<<n):
        rs=r(C,S); rd=r(D,S); cap=kappa(C,S,E)
        assert cap==kappa(D,S,E)==S.bit_count()-rs-rd
        assert projrank(C,S)+projrank(D,S)==S.bit_count()+cap
        assert projrank(C,S)==dim-r(C,E^S)
        assert rs==gf2rank(c for c in C if c&~S==0)
        cut+=1
    if full:
        for p in partitions(n):
            w=W(C,p); wd=W(D,p)
            assert w+wd==sum(kappa(C,S,E) for S in p)
            assert w==dim-sum(dim-projrank(C,E^S) for S in p)
            assert wd==sum(projrank(C,S) for S in p)-dim
            part+=1
            for i in range(n):
                b=1<<i; B=next(S for S in p if S&b)
                Cnew=frozenset(c for c in C if not c&b)
                Dnew=frozenset(d&~b for d in D)
                pn=tuple(S&~b for S in p if S&~b)
                assert len(Cnew)*len(Dnew)==1<<(n-1)
                assert W(C,p)-W(Cnew,pn)==projrank(C,b)-projrank(frozenset(c for c in C if c&~B==0),b)
                assert W(D,p)-W(Dnew,pn)==sum(projrank(C,S)+projrank(C,b)-projrank(C,S|b) for S in p if S!=B)
                causal+=1
    for k in range(n+1):
        ac,ad=a(C,k),a(D,k)
        # Stabilizer elements represented as (X support, Z support).
        low=[c|(d<<n) for c in C for d in D if (c|d).bit_count()<=k]
        assert gf2rank(low)==ac+ad
        # Number of distinct low-weight stabilizer sign patterns on the full Pauli orbit.
        if full:
            bc=list(span(c for c in C if c.bit_count()<=k)); bd=list(span(d for d in D if d.bit_count()<=k))
            signatures=Counter(tuple((v&u).bit_count()%2 for u in bc)+tuple((w&u).bit_count()%2 for u in bd) for v in range(1<<n) for w in range(1<<n))
            assert len(signatures)==1<<(ac+ad)
            assert set(signatures.values())=={1<<(2*n-ac-ad)}
        stabilizer+=1
    if full:
        # Direct coefficient count for each pair, not a floating point simulation.
        for x,y in product(range(1<<n),repeat=2):
            count=sum((z^x in C) and (z^y in C) for z in range(1<<n))
            assert count==(len(C) if x^y in C else 0)
        # Fourier multiplier via character sum.
        for x in range(1<<n):
            assert sum((-1)**((x&d).bit_count()%2) for d in D)==(len(D) if x in C else 0)
    return cut,part,causal,stabilizer

def tensor_code(L):
    pts=list(product(range(3),repeat=L)); basis=[]
    for t in product(range(2),repeat=L):
        basis.append(sum((1<<i) for i,p in enumerate(pts) if all(x==2 or x==y for x,y in zip(p,t))))
    return span(basis),pts

def main():
    totals=[0]*4; codes=0
    for n in range(1,5):
        cs=all_codes(n); assert len(cs)=={1:2,2:5,3:16,4:67}[n]
        for C in cs:
            codes+=1; vals=verify(n,C); totals=[x+y for x,y in zip(totals,vals)]
    print('All subspaces n=1..4:',codes,'; cut, partition, causal, stabilizer checks:',totals)
    C,pts=tensor_code(2); n=len(pts); E=(1<<n)-1; D=dual(C,n)
    print('Tensor depth 2 additional checks:',verify(n,C,False))
    tri=Counter(); classical=Counter()
    for t in combinations(range(n),3):
        S=sum(1<<i for i in t); line=sum(len({pts[i][j] for i in t})>1 for j in range(2))==1
        assert kappa(C,S,E)==(2 if line else 3)
        tri[kappa(C,S,E)]+=1
        classical['primal nonuniform']+=projrank(C,S)<3
        classical['dual nonuniform']+=projrank(D,S)<3
    print('Triple capacity counts:',dict(tri),'classical:',dict(classical))
    for name,V in [('C',C),('D',D)]:
        rho=max(Fraction(r(V,S),S.bit_count()) for S in range(1,1<<n))
        assert rho==Fraction(log2(len(V)),n)
        print(name,'density',rho,'low-weight span dimensions',[a(V,k) for k in range(n+1)])
    # Depth three: independent rank-only audit (do not enumerate the 19-dimensional dual).
    C3,pts3=tensor_code(3); n3=len(pts3); E3=(1<<n3)-1
    lines=[]
    for axis in range(3):
        for fixed in product(range(3),repeat=2):
            lines.append(sum(1<<i for i,p in enumerate(pts3) if tuple(p[j] for j in range(3) if j!=axis)==fixed))
    assert gf2rank(lines)==19
    assert all(all((g&c).bit_count()%2==0 for c in C3) for g in lines)
    assert min(c.bit_count() for c in C3 if c)==8
    assert gf2rank(c for c in C3 if c.bit_count()==8)==8
    for t in combinations(range(n3),3):
        S=sum(1<<i for i in t); line=sum(len({pts3[i][j] for i in t})>1 for j in range(3))==1
        cap=projrank(C3,S) # no primal word supported on S
        assert cap==(2 if line else 3)
    print('Tensor depth 3: all 2925 triples, 27 line checks, rank 19, primal minimum 8 verified')
    # General finite group controls, with nonnormal subgroups included.
    from itertools import permutations
    def subgroup_family(G, mul, e):
        def close(S):
            S=set(S)|{e}
            while True:
                T=S|{mul(a,b) for a in S for b in S}
                if T==S: return frozenset(S)
                S=T
        found={frozenset({e})}; pending=list(found)
        while pending:
            H=pending.pop()
            for a in G:
                if a not in H:
                    K=close(set(H)|{a})
                    if K not in found: found.add(K); pending.append(K)
        return found
    def verify_groups(G,mul,e,abelian_moduli=None):
        subs=subgroup_family(G,mul,e); m=len(e); cuts=0
        for J in subs:
            sizes=[sum(all(x[j]==e[j] for j in range(m) if j!=i) for x in J) for i in range(m)]
            private=1
            for v in sizes: private*=v
            assert len(J)%private==0
            cosets={frozenset(mul(x,j) for j in J) for x in G}
            assert len(cosets)*len(J)==len(G)
            assert all(len(y)==len(J) for y in cosets)
            for x,y in product(G,repeat=2):
                assert len({mul(x,j) for j in J}&{mul(y,j) for j in J})==(len(J) if frozenset(mul(x,j) for j in J)==frozenset(mul(y,j) for j in J) else 0)
            if abelian_moduli:
                N=1
                for q in abelian_moduli: N*=q
                # Characters, using exact roots-of-unity exponents as rational phases.
                D={d for d in G if all(sum(Fraction(a*b,q) for a,b,q in zip(x,d,abelian_moduli)).denominator==1 for x in J)}
                assert len(D)*len(J)==N
                ds=[sum(all(x[j]==e[j] for j in range(m) if j!=i) for x in D) for i in range(m)]
                prods=1; dualprivate=1
                for i in range(m):
                    prods*=len({x[i] for x in J}); dualprivate*=ds[i]
                assert len(D)*len(J)==dualprivate*prods
                # Exponentiated conservation equality, all integers.
                num=1; den=1
                for i in range(m):
                    num*=len(J)
                    den*=sizes[i]*sum(x[i]==e[i] for x in J)
                assert N*den==num*private*dualprivate
                cuts+=m
        return len(subs),cuts
    mods=(2,4,2); G=list(product(*(range(q) for q in mods)))
    abelian_result=verify_groups(G,lambda x,y:tuple((u+v)%q for u,v,q in zip(x,y,mods)),(0,0,0),mods)
    S3=list(permutations(range(3))); G=list(product(S3,range(2)))
    b=verify_groups(G,lambda x,y:(tuple(x[0][y[0][i]] for i in range(3)),(x[1]+y[1])%2),((0,1,2),0))
    print('General subgroup audit: Z2 x Z4 x Z2:',abelian_result,'; S3 x Z2:',b)
    print('PASS')
if __name__=='__main__': main()
