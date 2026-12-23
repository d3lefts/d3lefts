"""Exact check: the [17,4,7] code is distance-saturated but not intersecting."""
from itertools import combinations

cols = [1, 1, 1, 2, 2, 2, 4, 4, 4, 7, 8, 8, 8, 11, 13, 14, 15]

def facts(cols, r):
    word = lambda m: sum((bin(m & c).count("1") & 1) << i for i, c in enumerate(cols))
    ws = {m: word(m) for m in range(1, 1 << r)}
    assert all(ws.values())
    wt = {m: bin(w).count("1") for m, w in ws.items()}
    d = min(wt.values())
    mins = [m for m in ws if wt[m] == d]
    span = {0}
    for m in mins:
        span |= {s ^ m for s in span}
    return dict(n=len(cols), dim=r, d=d, min_words=len(mins), spans=len(span) == 1 << r,
                min_words_meet_all=all(ws[m] & w for m in mins for w in ws.values()),
                disjoint_pairs=sum(not ws[a] & ws[b] for a, b in combinations(ws, 2)))

f = facts(cols, 4)
assert (f["n"], f["dim"], f["d"]) == (17, 4, 7) and f["spans"] and f["min_words_meet_all"]
assert f["disjoint_pairs"] > 0
print("example", f)
g = facts([1, 2, 3, 4, 5, 6, 7], 3)  # control: the simplex code is intersecting
assert g["disjoint_pairs"] == 0
print("control", g)
