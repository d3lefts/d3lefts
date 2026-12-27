"""Adversarial replay for the matched-strip threshold and the exact q=65 purchase.
Uses no generator routines. Build all 576 two-report marginal differences directly
as signed integer counts on individual measured sign patterns, without coarse flags.
"""
import numpy as np
from itertools import product,permutations
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
import json
if not __debug__:raise RuntimeError('Assertions required')
# All rank-one sign matrices, deduplicated. B_i is one flip on a chosen line.
cells=list(product(range(3),repeat=2))
scalar=[tuple(u[i]*v[j] for i,j in cells) for u in product((-1,1),repeat=3) for v in product((-1,1),repeat=3) if u[0]==1]
A=np.asarray(scalar,dtype=np.int32)
assert A.shape==(32,9)
def dist(s):
    active=np.array([i for i in range(9) if s>>i&1])
    weights=2**np.arange(len(active))
    def hist(X):
        return np.bincount((X[:,active]<0)@weights,minlength=1<<len(active)).astype(np.int32)
    missing=[i for i in range(9) if i not in active]
    h=next(e for e in (0,1) if len({cells[i][e] for i in missing})==1)
    j=cells[missing[0]][h]
    bins=[3*hist(A)]
    for label in [(j+n)%3 for n in range(3)]:
        sel=np.array([i for i,k in enumerate(cells) if k[h]==label])
        plus=np.repeat(A,3,axis=0)
        plus[np.arange(len(plus)),np.tile(sel,32)]*=-1
        bins.append(hist(plus))
    assert all(int(b.sum())==96 for b in bins)
    return np.stack(bins)
strips=sorted({sum(1<<n for n,c in enumerate(cells) if c[t]!=r or c[1-t]==add) for t,r,add in product(range(2),range(3),range(-1,3))})
assert len(strips)==24
J=np.array([[3,-1,-1,-1],[-1,-1,1,1],[-1,1,-1,1],[-1,1,1,-1]],dtype=np.int32)
assert J.sum()==0
D=[dist(m) for m in strips]
mass=0
for M,N in product(D,repeat=2):
    delta=M.T@J@N
    assert not delta.any()
    mass+=delta.size
print('PASS 576 paired report shapes,',mass,'individual diagonal entries agree for the two mixtures')
# Direct expectation difference from local flipped signs.
from math import prod
rect=[set(n for n,(i,j) in enumerate(cells) if i!=r and j!=s) for r,s in product(range(3),repeat=2)]
perm=[set(n for n,(i,j) in enumerate(cells) if j!=pi[i]) for pi in permutations(range(3))]
def value(x,R):return sum(prod(int(x[v]) for v in m) for m in R)
def vector(x):return [F(1+value(x,rect),18),F(value(x,perm),6)]
pure=A[0];flipped=pure.copy();flipped[1]*=-1
z=[vector(pure)]+[vector(flipped)]*3
evals=[sum(J[i,j].item()*z[i][t]*z[j][t] for i,j in product(range(4),repeat=2))/9 for t in range(2)]
L,T=evals;L=L*F(9,5)
assert L==F(16,135) and T==F(16,27)
assert L/(F(8,9)+L-T)==F(2,7)
print('PASS affine threshold from signed state scores at the two endpoints',L,T)
# Verify each actual layer covers each rectangle in each coordinate and is a legitimate design.
def as_set(m):return {i for i in range(9) if m>>i&1}
data=json.loads((Path(__file__).parent/'tables/original_65.json').read_text())
for key,k in [('unrestricted_layers',65),('cartesian_layers',72)]:
    FAM=data[key]; assert len(FAM)==k
    JNT={tuple(y) for T in FAM for y in T}
    assert len(JNT)==3*k
    left,right=map(set,zip(*JNT))
    assert (set(product(left,right))==JNT)==(k==72)
    for layer in FAM:
        assert len(layer)==3
        for x in zip(*layer):
            assert set(x)<=set(strips)
            assert all(sum(r<=as_set(m) for m in x)==1 for r in rect)
            assert all(not p<=as_set(m) for p in perm for m in x)
print('PASS direct 195 and 216 purchase validation with legal layer partitions')
# Capacity calculation from all 512 bit sets instead of the formula for p(r).
capacities=sorted([sum(r<=as_set(m) for r in rect) for m in range(512) if all(not p<=as_set(m) for p in perm)],reverse=True)
assert len(capacities)==478
hit=[sum(capacities[:i])//9 for i in range(479)]
assert min(a*b for a,b in product(range(1,479),repeat=2) if a*hit[b]>=65 and b*hit[a]>=65)==216
assert (9*65)//max(capacities)==195
print('PASS capacity bounds by complete search of 478 by 478 sizes')

