# Extracted verbatim from research/nightfall/2026-12-09-branch-magic/manuscript/verify_all.py (commit 1579c20).
"""Exact finite base-case audit for the observation transport manuscript.
Python 3 standard library; no numerical solver. Analytic induction is in manuscript.
"""
from itertools import product, combinations
from collections import Counter

def parity(x): return x.bit_count() % 2
FULL=127
K={sum(parity(a&p)<<(p-1) for p in range(1,8)) for a in range(8)}
D={u for u in range(128) if all(not parity(u&v) for v in K)}
assert len(K)==8 and len(D)==16 and D==K|{v^FULL for v in K}
assert min(u.bit_count() for u in D-K)==3
assert all(u.bit_count()==4 for u in K-{0})
# Enumerate all normalizer Pauli pairs (a,b) and classify by logical X/Z labels.
# Independently obtain classical access by comparing projected affine distributions.
authorized=[]
for S in range(128):
    proj=[Counter((v^(FULL if bit else 0))&S for v in K) for bit in (0,1)]
    classes={(int(a not in K),int(b not in K)) for a in D for b in D if not ((a|b)&(FULL^S))}
    if proj[0]==proj[1]:
        assert classes=={(0,0)}
    else:
        assert not (proj[0].keys() & proj[1].keys())
        assert classes==set(product(range(2),repeat=2))
        authorized.append(S)
    # Verify same access from linear parity, and one-coordinate conditional transition.
    assert (proj[0]!=proj[1])==any(not (u & (FULL^S)) for u in D-K)
    for j in range(7):
        if S>>j&1: continue
        T=S|(1<<j)
        if proj[0]==proj[1]:
            p=[Counter((v^(FULL if bit else 0))&T for v in K) for bit in (0,1)]
            if p[0]==p[1]:
                for z in proj[0]:
                    assert p[0][z]*proj[1][z]==p[1][z]*proj[0][z]
# Independent direct partial traces of all four encoded matrix units.
# Their entries are integer counts divided by eight.
def reduced_unit(S, a, b):
    out=Counter()
    for u in K:
        for v in K:
            x=u^(FULL if a else 0); y=v^(FULL if b else 0)
            if not ((x^y)&(FULL^S)):
                out[x&S,y&S]+=1
    return out
for S in range(128):
    same=reduced_unit(S,0,0)==reduced_unit(S,1,1)
    zero=not reduced_unit(S,0,1) and not reduced_unit(S,1,0)
    assert (same and zero)==(S not in authorized)
assert min(s.bit_count() for s in authorized)==3
assert all((FULL^S not in authorized) for S in authorized)
assert len(authorized)==64
# Minimum logical representatives and dual check generation by explicit enumeration.
weights={t:min((a|b).bit_count() for a in D for b in D if (int(a not in K),int(b not in K))==t) for t in product(range(2),repeat=2)}
assert weights=={(0,0):0,(0,1):3,(1,0):3,(1,1):3}
print('128 subsets: exact classical and quantum access structures agree;',len(authorized),'authorized')
print('512 exact reduced matrix units: constant-channel criterion agrees')
print('all logical Pauli minimum weights:',weights)
# Verify recursive access minimum by exhaustive enumeration of 128 parent patterns.
for depth in range(1,6):
    prev=3**(depth-1)
    assert min(S.bit_count()*prev for S in authorized)==3**depth
    N=22*7**depth; r=7+22*(7**depth-1)//2
    assert r==11*7**depth-4
    print('depth, length, dimension, support, Clifford, arbitrary, gap:',depth,N,r,4*3**depth,9*3**depth,10*3**depth,3**depth)
print('PASS: finite base and recurrence arithmetic; not an independent proof of induction')
