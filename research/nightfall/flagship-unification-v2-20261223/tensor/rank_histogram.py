#!/usr/bin/env python3
"""Tensor-rank histogram of coefficient tensors in (F_2^2)^{⊗L}, L = 1..4, by BFS over sums of
rank-one tensors; also minimum/maximum codeword weights of C_L = [3,2,2]^{⊗L}. Stdlib only."""
from itertools import product
from collections import deque, Counter
G = [(1, 0, 1), (0, 1, 1)]  # [3,2,2] generator rows
for L in range(1, 5):
    idx = list(product(range(2), repeat=L))          # coefficient positions
    pos = {j: n for n, j in enumerate(idx)}
    vecs = [(1, 0), (0, 1), (1, 1)]
    pures = set()
    for a in product(vecs, repeat=L):
        m = 0
        for j in idx:
            v = 1
            for t in range(L):
                v &= a[t][j[t]]
            if v:
                m |= 1 << pos[j]
        pures.add(m)
    dist = {0: 0}; q = deque([0])
    while q:
        x = q.popleft()
        for p in pures:
            y = x ^ p
            if y not in dist:
                dist[y] = dist[x] + 1; q.append(y)
    hist = dict(sorted(Counter(dist.values()).items()))
    coords = list(product(range(3), repeat=L))
    def weight(m):
        w = 0
        for i in coords:
            s = 0
            for j in idx:
                if m >> pos[j] & 1:
                    g = 1
                    for t in range(L):
                        g &= G[j[t]][i[t]]
                    s ^= g
            w += s
        return w
    ws = [weight(m) for m in range(1, 1 << (2 ** L))] if L <= 3 else None
    line = f"L={L}: pure={len(pures)} tensors={len(dist)} hist={hist}"
    if ws:
        line += f" minw={min(ws)} #min={ws.count(min(ws))} maxw={max(ws)}"
    print(line)
