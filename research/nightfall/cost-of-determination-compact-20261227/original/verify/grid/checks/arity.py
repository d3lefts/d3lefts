"""Literal tests for the two extremal constructions. The search works on words."""
from itertools import product, combinations, combinations_with_replacement
if not __debug__: raise RuntimeError("Assertions must be enabled")

def radius(columns,h):
    # Minimax distance to a receipt. Symbols not appearing in the column never help.
    return min(max(sum(v[i]!=r for v,r in zip(columns,word)) for i in range(h))
               for word in product(*(set(v) for v in columns)))
n=0
for h in range(2,6):
    eye=[tuple(int(c==t) for c in range(h)) for t in range(h)]
    for m in range(0,7):
        full=radius([tuple(range(h))]*m,h)
        single=min(radius(cols,h) for cols in combinations_with_replacement(eye,m))
        for t in range(m+2):
            assert (full<=t)==(m<=h*t//(h-1)), (h,m,t)
            assert (single<=t)==(m<=h*t), (h,m,t)
            n+=1
print('PASS',n,'full-symbol and singleton report thresholds, h=2..5, length 0..6')
# On 3 worlds enumerate every partition per informative label, all located losses,
# and compute the minimum worst mismatch after removal by direct word enumeration.
ident=(0,1,2)
parts=[ident,(0,1,1),(0,1,0),(0,0,1)]
n=0
for m in range(5):
    menus=list(product(parts,repeat=m))
    for s in range(m+1):
        radii=[min(radius(V,3) for V in combinations(menu,m-s)) for menu in menus]
        for t in range(m+1):
            assert (max(radii)<=t)==(m<=s+3*t//2)
            assert (min(radii)<=t)==(m<=s+3*t)
            n+=len(radii)
assert radius([ident]*3,3)==2 and radius(parts[1:],3)==1
print('PASS',n,'three-case catalogue/budget combinations incl. erasures, length 0..4')
# Single loss on a product of tasks with an overlap at label 1.
# Enumerate all worlds and received words without factoring the compatibility test.
from collections import defaultdict
H=range(3); weights=(1,4); edges=({0,1},{0,1,2})
def distribution(usebits):
    tasks=[(E,w,dict(zip(sorted(E),cols))) for E,w in zip(edges,weights)
           for cols in (product(H,repeat=len(E)) if usebits else [tuple(0 for _ in E)])]
    # Restrict to one assignment per edge for direct joint world test.
    if usebits: tasks=[(E,w,dict(zip(sorted(E),range(len(E))))) for E,w in zip(edges,weights)]
    def produce(x,i):
        return tuple((int(x[j]==c[i]) if usebits else x[j]) for j,(E,w,c) in enumerate(tasks) if i in E)
    return [(x,tuple(produce(x,i) for i in H)) for x in product(H,repeat=2)]
n=0
for k in range(4):
  for U in combinations(H,k):
    for bits in [True,False]:
      data=distribution(bits)
      for s,t in product(range(k+1),repeat=2):
        risk=0
        for R in combinations(U,k-s):
          for receipt in product(*({z[i] for _,z in data} for i in R)):
            possible=[x for x,z in data if sum(z[i]!=r for i,r in zip(R,receipt))<=t]
            if possible:
              risk=max(risk,min(max(max((w if x[j]==a[j] else 0) for j,w in enumerate(weights))
                                    for x in possible) for a in product(H,repeat=2)))
        d=s+(3*t if bits else 3*t//2)
        expected=max([0]+[w for w,E in zip(weights,edges) if len(E.intersection(U))<=d])
        assert risk==expected
        n+=1
print('PASS',n,'joint cases with two weights and overlapping supports')

