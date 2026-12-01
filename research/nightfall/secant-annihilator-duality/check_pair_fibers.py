# Pair fiber multiplicity M(R) for R = {e_i} ∪ {e_i+e_j} in F_2^m (vectors as int bitmasks).
import itertools, sys
def M(R):
    D = list(R) + [0]
    cnt = {}
    for a in D:
        for b in D:
            z = a ^ b
            if z: cnt[z] = cnt.get(z, 0) + 1
    return max(cnt.values())
for m in range(3, 11):
    basis = [1 << i for i in range(m)]
    pairs = [(1 << i) | (1 << j) for i, j in itertools.combinations(range(m), 2)]
    R = basis + pairs
    print(f"m={m:2d} |R|={len(R):3d} rank={m} M(R)={M(R)}  (2m={2*m})")
