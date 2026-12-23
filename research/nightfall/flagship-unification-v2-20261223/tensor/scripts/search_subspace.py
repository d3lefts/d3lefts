#!/usr/bin/env python3
import random, json, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from subspace_threshold import rel_distance, singular_test
import sympy as sp
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
N = int(sys.argv[2]) if len(sys.argv) > 2 else 30
bad = 0; done = 0
for trial in range(N):
    k = random.choice([2, 3]); n = random.randint(k+1, 5 if k == 3 else 6)
    while True:
        G = [[random.randint(-2, 2) for _ in range(n)] for _ in range(k)]
        if sp.Matrix(G).rank() == k: break
    m = random.randint(0, k-1)
    while True:
        W = [[random.randint(-2, 2) for _ in range(k)] for _ in range(m)]
        if m == 0 or sp.Matrix(W).rank() == m: break
    d = rel_distance(G, W)
    rmax = min(d + 1, 4)
    res, _ = singular_test(G, W, rmax)
    thr = 0
    for r in range(1, rmax+1):
        if res[r][0] and res[r][1]: thr = r
        else: break
    ok = (thr == d) if d + 1 <= 4 else (thr == rmax)
    done += 1
    if not ok: bad += 1
    print(json.dumps({"G": G, "W": W, "d_rel": d, "thr": thr, "rmax": rmax, "res": {r: res[r] for r in res}, "ok": ok}), flush=True)
print("DONE", done, "BAD", bad)
