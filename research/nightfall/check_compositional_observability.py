"""Author-side exact tensor locality/word-length check; not independent peer review.
Run python3 research/nightfall/check_compositional_observability.py.
"""
from collections import Counter, deque
from itertools import product

def labels(L):
    out = []
    for s in product((1, 2, 3), repeat=L):
        a = [1]
        for z in s:
            a = [b * ((z >> i) & 1) for i in range(2) for b in a]
        out.append(sum(b << i for i, b in enumerate(a)))
    return out

def audit(L):
    r = 2**L
    n = 3**L
    size = 1 << r
    # Direct evaluation of every coefficient tensor on every Segre label.
    lab = labels(L)
    weights = [sum((x & a).bit_count() % 2 for a in lab) for x in range(size)]
    d = min(w for w in weights if w)
    assert d == r
    assert max(weights) == 2 * 3**(L-1)
    # Independently generate the rank-one tensors by coefficient tensor products.
    pure = [1]
    for i in range(L):
        shift = 1 << i
        pure = [z for x in pure for z in (x, x << shift, x | (x << shift))]
    assert len(set(pure)) == n
    assert set(pure) == {x for x,w in enumerate(weights) if w == d}
    # Exact shortest paths from zero in the minimum-weight Cayley graph.
    dist = [-1] * size
    dist[0] = 0
    q = deque([0])
    while q:
        x = q.popleft()
        for g in pure:
            y = x ^ g
            if dist[y] < 0:
                dist[y] = dist[x] + 1
                q.append(y)
    assert min(dist) == 0
    hist = dict(sorted(Counter(dist).items()))
    assert hist[0] == 1 and hist[1] == n and sum(hist.values()) == size
    return {"L": L, "codewords": size, "weights": dict(sorted(Counter(weights).items())),
            "composition_rank_histogram": hist, "R_d": size*(n+1),
            "algebra_dimension": size*size}

if __name__ == "__main__":
    for L in range(1,5):
        print(audit(L))
