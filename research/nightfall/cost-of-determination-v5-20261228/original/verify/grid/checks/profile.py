"""Independent finite tests of the common profile and its single-observable realization."""
from itertools import combinations,product
from fractions import Fraction
from collections import defaultdict
from math import gcd,prod
if not __debug__:raise ValueError("assertions required")
def mask(f,n):return [i for i in range(n) if (1<<i)&f]
def hit(E,V):return all(E0&V for E0 in E)
def minimal(E):return {S for S in E if not any(U!=S and U&S==U for U in E)}
def blocker(E,m):return minimal([V for V in range(1<<m) if hit(E,V)])
def allprofiles():
    count=0
    for n in range(1,4):
        full=(1<<n)-1;sub=range(full+1)
        for a in product(range(3),repeat=full+1):
            risk=lambda u,q:max((t for e,t in enumerate(a) if (e&u).bit_count()<q),default=0)
            p=[risk(full^z,1) for z in sub]
            basis={z:p[z] for z in sub if p[z]>max((p[v] for v in sub if v!=z and v&z==v),default=0)}
            assert all(a[z]==v for z,v in basis.items())
            for z in sub:
                assert p[z]==max((v for f,v in basis.items() if f&z==f),default=0)
            for U in sub:
                for q in range(1,n+2):
                    r=risk(U,q)
                    assert r==max((p[full^(U&~D)] for D in sub if D.bit_count()<q),default=0)
                    assert r==max((v for f,v in basis.items() if (f&U).bit_count()<q),default=0)
                costs=[sum(1 if U>>i&1 else n+1 for i in mask(T,n)) for T in sub]
                assert min(risk(T,1) for T in sub if costs[T]<=n)==risk(U,1)
            count+=1
    print('PASS',count,'raw loss tables, jumps, reconstruction, price probes and every damage level')
def dual():
    for H in range(1<<16):
        E=set(mask(H,16))
        assert blocker(blocker(E,4),4)==minimal(E)
    print('PASS 65,536 four-label edge families, including empty family and empty edge')
def damaged(U,s,t):
    # Exhaust the actual possible received ternary words, '?' denotes known erasure.
    v=mask(U,3)
    for x in range(8):
        for w in product((-1,0,1),repeat=len(v)):
            if w.count(-1)<=s and sum(z!=((x>>i)&1) for i,z in zip(v,w) if z!=-1)<=t:yield w,x
def noisy():
    ex=0
    for U,s,t in product(range(8),range(4),range(4)):
        B=defaultdict(set)
        for w,x in damaged(U,s,t):B[w].add(x)
        pairs={(x,y) for L in B.values() for x in L for y in L}
        assert pairs=={(x,y) for x,y in product(range(8),repeat=2) if ((x^y)&U).bit_count()<=s+2*t}
        ex+=1
    print('PASS',ex,'literal common-record tests under erasures and substitutions')
def quantum():
    # Direct partial traces on diagonal states, plus the operator-norm upper witness.
    tests=0
    for m in range(1,4):
        I=(1<<m)-1
        for family in range(1,1<<(I+1)):
            terms=mask(family,I+1)
            tags=1<<(len(terms)-1).bit_length()
            weights={e:(3*e+family)%7+1 for e in terms}
            base=[(tag,z) for tag in range(tags) for z in range(2<<(m))]
            def part(tag,z):
                if tag>=len(terms):return 0
                e=terms[tag];return weights[e]*(-1)**((z&((I^e)|(I+1))).bit_count())
            vals=[part(i,z) for i,z in base]
            for idx,e in enumerate(terms):
                diff=[(1 if a>0 else -1) if i==idx else 0 for (i,z),a in zip(base,vals)]
                assert sum(diff)==0 and sum(a*b for a,b in zip(vals,diff))==weights[e]*sum(map(abs,diff))
                for i in range(m):
                    trace=defaultdict(int)
                    for (l,z),a in zip(base,diff):trace[(l,z&~(1<<i))]+=a
                    assert any(trace.values())==bool(e>>i&1)
            for u in range(I+1):
                # Retain exactly those terms whose entire Pauli support is in one report.
                # Each diagonal residual eigenvalue comes from one tag.
                dist=max(abs(a) if i>=len(terms) or not terms[i]&u else 0 for (i,z),a in zip(base,vals))
                assert dist==max((weights[e] for e in terms if not e&u),default=0)
                tests+=1
    print('PASS',tests,'single-observable clean menus, full diagonal residual norms and partial traces')
def catalog():
    # The same incidence encoded by integer rows. Verify via survivor gcd directly.
    P=[2,3,5,7,11,13,17,19]
    count=0
    for family in range(1,256):
        edges=mask(family,8)
        coefficients=[prod(p for e,p in zip(edges,P) if not e>>i&1) for i in range(3)]
        for U,q in product(range(8),range(1,5)):
            result=all(gcd(*(coefficients[i] for i in mask(U&~D,3)))==1 for D in range(8) if D.bit_count()<q)
            assert result==all((e&U).bit_count()>=q for e in edges)
            count+=1
    print('PASS',count,'rank-one integer catalogue tests including impossible instances')
if __name__=='__main__':
    noisy();allprofiles();dual();quantum();catalog()

