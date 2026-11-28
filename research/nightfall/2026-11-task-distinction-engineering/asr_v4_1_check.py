from fractions import Fraction as F
from collections import Counter

def spaces(n):
    ss={frozenset([0])}; layer=ss
    for k in range(n):
        layer={s|frozenset(x^v for x in s) for s in layer for v in range(1,1<<n) if v not in s}
        ss |= layer
    return ss
stats=Counter()
for n in range(6):
    masks=range(1<<n); card=[a.bit_count() for a in masks]
    slopes=sorted({F(p,q) for p in range(1,n+2) for q in range(1,n+1)}|{F(0),F(n+2)})
    Ls=set(slopes[1:])|{(a+b)/2 for a,b in zip(slopes,slopes[1:])}
    for D in spaces(n):
        stats['codes']+=1
        ranks=[sum((v&~a)==0 for v in D).bit_length()-1 for a in masks]; dim=len(D).bit_length()-1
        weights=[min(card[a] for a in masks if ranks[a]>=j) for j in range(dim+1)]
        density=[]
        for s in masks:
            R={v&~s for v in D}; vals=[]
            for b in masks:
                if b&s==0:
                    rank=sum((v&~b)==0 for v in R).bit_length()-1
                    assert rank==ranks[s|b]-ranks[s]
                    stats['residual rank checks']+=1
                    if rank: vals.append(F(card[b],rank))
            density.append(min(vals,default=F(10**9)))
        previous_core=0
        for L in sorted(Ls):
            vals=[L*ranks[a]-card[a] for a in masks]; mx=max(vals)
            opt=[a for a in masks if vals[a]==mx]; core=opt[0]
            for a in opt: core &= a
            feasible=[s for s in masks if density[s]>=L]
            assert core in opt and core in feasible and all((s&core)==core for s in feasible)
            jbest=[j for j in range(dim+1) if L*j-weights[j]==mx]
            assert jbest and card[core]==min(weights[j] for j in jbest)
            stats['core threshold checks']+=1
            assert previous_core & core == previous_core
            previous_core=core
            stats['nested core checks']+=1
        for c in [F(2),F(5,2),F(8,3),F(3),F(4),F(6)]:
            for t in range(n+2):
                direct=max(card[a] for a in masks if card[a]-c*ranks[a]<=t)
                via=max(min(n,int(t+c*j)) for j in range(dim+1) if weights[j]<=t+c*j)
                assert direct==via; stats['profile checks']+=1
        for m in range(2,17):
            c=2+F(2,m)
            for A in masks:
                if any(A!=B and A&B==A and card[B]-card[A]<=c*(ranks[B]-ranks[A]) for B in masks): continue
                R={v&~A for v in D}; fibers={}
                for S in masks:
                    if S&A or card[S]>2: continue
                    rep=min(S^v for v in R); fibers.setdefault(rep,[]).append(S)
                assert fibers[0]==[0]
                for fiber in fibers.values():
                    if fiber==[0]:continue
                    assert sum(F(1,card[s]) for s in fiber)<=F(m,2)
                    stats['actual closed fibers']+=1
for m in range(2,1001):
    for j in range(1,m+2):
        for singleton in (0,1):
            if j==1 or 2*j-singleton>(2+F(2,m))*(j-1):
                assert F(j+singleton,2)<=F(m,2)
                stats['abstract pattern checks']+=1
print(stats)
print("total checks (excluding code count):", sum(v for k,v in stats.items() if k != "codes"))
