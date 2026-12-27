#!/usr/bin/env python3
"""Independent rank-history brute enumerator; no closed-form bound or DP.
Exhausts all legal I/D rank schedules through t, using the elementary
potential updates I:s -> 2s, D:s -> ceil(s/5). Mathematical proof of these
updates is separate from this checker.
"""
from itertools import product
from collections import Counter

def run(k, m, t):
    nvalid = 0
    bestrank = {}
    globalmin = None
    argmin = None
    for tail in product('DI', repeat=t-1):
        rank = 1
        phases = 1
        for letter in tail:
            if letter == 'I':
                rank += 1
                if rank > k: break
                phases *= 2
            else:
                phases = (phases + 4) // 5
        else:
            nvalid += 1
            orbit_classes = phases * (9**(k-rank))
            bestrank[rank] = min(bestrank.get(rank,orbit_classes),orbit_classes)
            if globalmin is None or orbit_classes < globalmin:
                globalmin = orbit_classes
                argmin = (rank,''.join(tail),phases)
    return nvalid,globalmin,argmin,dict(sorted(bestrank.items()))

if __name__ == '__main__':
    results=((8,11,9,255,26,25),(15,21,18,130918,126,125))
    for k,m,t,expected_paths,expected_min,cap in results:
        paths,minimum,argmin,byrank=run(k,m,t)
        assert paths==expected_paths,(k,paths)
        assert minimum==expected_min,(k,minimum)
        assert minimum>cap,(k,minimum,cap)
        print(f"INDEPENDENT EXHAUSTIVE k={k}: {paths} valid histories, minimum {minimum} > capacity {cap}, argmin={argmin}")
        print("  per-rank minima:",byrank)
    print("PASS: all legal rank histories, exact integer arithmetic")
