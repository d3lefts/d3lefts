#!/usr/bin/env python3
"""Exact integer lower bound for adaptive powered-linear oracles.
Standalone closed-form checker. Does NOT implement the alternative schedule search.
"""
from math import ceil

def witness(Q, h, k, m, t):
    assert 1 < h and (Q - 1) % h == 0 and 1 <= t <= m and k >= 1
    L = 1 + (Q - 1) // h
    rows = []
    for r in range(1, min(k, t)+1):
        den = L ** (t-r)
        phases = (h ** (r-1) + den - 1) // den
        signals = (Q ** (k-r)) * phases
        rows.append((r, phases, signals))
    bottleneck = min(v for _,_,v in rows)
    return {"field_order":Q, "root_count":h, "k":k, "m":m, "t":t,
            "alphabet":L, "rank_phase_counts":rows,
            "minimum_surviving_orbits":bottleneck,
            "remaining_capacity":L**(m-t),
            "proves_impossible":bottleneck>L**(m-t)}

if __name__ == "__main__":
    for k,m,t,need in [(8,11,9,26),(15,21,18,126)]:
        item=witness(9,2,k,m,t)
        assert item["proves_impossible"] and item["minimum_surviving_orbits"] == need
        assert item["remaining_capacity"] == (25 if k==8 else 125)
        print(f"CERTIFIED ARITHMETIC k={k} m={m} t={t}: min={need} > {item['remaining_capacity']}")
        print("  " + " ".join(f"r{r}:{count}" for r,_,count in item["rank_phase_counts"]))
    assert witness(9,2,10,14,10)["proves_impossible"] is False
    print("PASS: exact closed-form inequalities (not a mechanized proof)")
