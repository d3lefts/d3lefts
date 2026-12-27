"""Exact finite check of the threshold theorem for coordinate-query trees.
This does NOT check arbitrary affine-query lower bounds or local cohomology.
Run: python3 check_thresholds.py
"""
from functools import lru_cache
from itertools import product
from hashlib import sha256

def exact_cost(rs, ts):
    n = sum(rs)
    offsets = [sum(rs[:i]) for i in range(len(rs))]
    masks = [((1 << r)-1) << o for r,o in zip(rs,offsets)]
    # bit=1 means zero coordinate. Label every possible zero pattern.
    positive = frozenset(x for x in range(1<<n)
                         if any((x & m).bit_count() >= t for m,t in zip(masks,ts)))
    @lru_cache(None)
    def solve(unknown, zeros):
        # Enumerate all completions, so no theorem formula enters recurrence.
        sub = unknown
        has_yes = has_no = False
        while True:
            if (zeros | sub) in positive: has_yes = True
            else: has_no = True
            if (has_yes and has_no) or sub == 0: break
            sub = (sub-1) & unknown
        if not has_yes: return -1  # no accepting completion; ignore in max
        if not has_no: return 0
        best = n+1
        bits = unknown
        while bits:
            b = bits & -bits
            bits ^= b
            z = solve(unknown ^ b, zeros | b)
            nz = solve(unknown ^ b, zeros)
            best = min(best, max(z+1 if z >= 0 else -1,nz))
        return best
    return solve((1<<n)-1,0)

def main():
    cases = 0
    for m in range(1,4):
        for rs in product(range(1,4),repeat=m):
            for ts in product(*(range(r+1) for r in rs)):
                expected = 0 if 0 in ts else 1+sum(t-1 for t in ts)
                actual = exact_cost(rs,ts)
                assert expected == actual, (rs,ts,expected,actual)
                cases += 1
    # Negative control: confusing static width with adaptive cost.
    assert exact_cost((2,2,2),(2,2,2)) == 4
    assert exact_cost((2,2,2),(2,2,2)) != 2
    print(f'PASS: {cases} threshold profiles; exact coordinate-query minimax; negative control PASS')
if __name__ == '__main__': main()
