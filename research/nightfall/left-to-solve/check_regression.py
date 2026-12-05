"""Finite C7 regression; no novelty claim. Python 3 stdlib only."""
from itertools import combinations, product

P = 7
E = [(1, 0), (0, 1)]
V = [(a,b) for a,b in product(range(P), repeat=2)
     if (a,b) != (0,0) and (a,b) < ((-a)%P,(-b)%P)
     and (a,b) not in E]
assert len(V) == 22
good = []
for R in combinations(V, 3):
    H = E + list(R)
    S = {(sum(b*v[0] for b,v in zip(B,H))%P,
          sum(b*v[1] for b,v in zip(B,H))%P)
         for B in product((0,1), repeat=5)}
    if len(S) == 32:
        good.append(R)
assert len(good) == 40
H = E + [(1,2),(1,4),(3,1)]
assert tuple(H[2:]) in good
# Separate direct graph-pair validation, not the subset-sum test.
C = [x for x in product(range(P), repeat=5)
     if all(sum(a*v[j] for a,v in zip(x,H))%P == 0 for j in (0,1))]
assert len(C) == 343
assert all(any((a-b)%P not in (0,1,6) for a,b in zip(x,y))
           for x,y in combinations(C,2))
# Restricted AME Hamming obstruction.
assert 16*(1+8+28) > 2**8
print("1540 configurations; 40 feasible; 343 codewords; 58653 pairs valid; AME Hamming inequality valid")
