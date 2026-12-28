"""Fresh referee tests for sections 3.4 through 3.8. Standard library only."""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
from itertools import combinations

def antichains(rows, chosen=()):
    if chosen:
        yield chosen
    for i, x in enumerate(rows):
        # Rows appear in increasing size, so only later supersets need removal.
        yield from antichains([y for y in rows[i+1:] if y & x != x], chosen+(x,))

def check(n):
    purchases=sorted(range(1<<n), key=int.bit_count)
    total=0
    @lru_cache(None)
    def measure(A,q):
        C=next(w.bit_count() for w in purchases if all((w&r).bit_count()>=q for r in A))
        H=len(A)
        # Any smaller sufficient subfamily survives one first deletion.
        for i in range(len(A)):
            c,h=measure(A[:i]+A[i+1:],q)
            if c==C:
                H=min(H,h)
        return C,H
    for p in range(2,n+1):
        for q in range(1,p):
            v,b=n-q+1,n-p
            opt=tight=0
            for A in antichains([x for x in purchases if x.bit_count()>=p]):
                total+=1
                c,h=measure(A,q)
                C,H=measure(A,p)
                a=c-q
                assert 0<=a<=b and c+p-q<=C and H*p>=C and h<=comb(v,a)
                opt=max(opt,F(h,H))
                if C-c==p-q:
                    tight=max(tight,F(h,H))
            if b<=v//2:
                formula=F(comb(v,b),2) if b else 1
                assert opt==tight==formula
    return total

# Direct counting by inclusion-exclusion on the INITIAL rows only.
# The extra rows exclude individual a-sets on this layer.
def witness(p,a):
    rows=([set(range(1,14)),set(range(14,27)),set(range(17,30))] if p==13 else
          [set(range(1,15)),set(range(15,29))])
    m=len(rows)
    assert all(len(r)==p for r in rows) and len(set.union(*rows))==p+a
    def avoid(I):
        return comb(32-len(set().union(*(rows[i] for i in I))),a)
    def exact(missed):
        other=set(range(m))-set(missed)
        return sum((-1)**k * avoid(missed+more) for k in range(len(other)+1)
                   for more in combinations(other,k))
    passing=exact(())
    private=[exact((i,)) for i in range(m)]
    assert min(private)>0
    # Passing a-sets force their unique complement rows. One additional row
    # per initial row is necessary even if single-wallet substitutes are used.
    h=passing+m
    rival=max(F(comb(32,min(16,32-p,j*p)),j+1) for j in range(33) if j+1!=m)
    lower=F(comb(32,a),m)-avoid((0,))
    assert F(h,m)>=lower>rival
    print(f'p={p} a={a} passing={passing} exclusive misses={private} H1={h} Hp={m}'
          f' ratio={F(h,m)} lower={lower} largest rival cap={rival}')

if __name__=='__main__':
    print('Antichains with demands, by N', {n:check(n) for n in range(2,6)})
    count=0
    for n in range(2,66):
        for p in range(2,n+1):
            for q in range(1,p):
                v,b=n-q+1,n-p
                M=min(b,v//2)
                direct=max(F(comb(v,a),1+(a+p-1)//p) for a in range(b+1))
                first=(M//p)*p
                assert direct==max(F(comb(v,a),1+(a+p-1)//p) for a in (first,M))
                count+=1
    print(count,'all-layer versus two-candidate comparisons')
    witness(13,16)
    witness(14,14)
