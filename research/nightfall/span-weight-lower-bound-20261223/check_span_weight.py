"""Exact checks for the spanning-weight lower bound (standard library only).

For random binary codes C: (1) sigma from spans of low-weight words equals the maximum
relative distance over all hyperplanes; (2) for k < sigma a nontrivial character of C is
trivial on every word of weight <= k, so the twisted memory has the same k-marginals, and
at k = sigma none is; (3) marginals of the uniform memory and its twist are compared as
exact integer matrices for n <= 6. Negative control: the false claim "no twist at
sigma - 1" must be rejected on every code. This tests the statements, not the proof.
"""
import random
from itertools import combinations, product

wt = lambda x: bin(x).count("1")

def reduce_(basis, x):
    for b in basis:
        x = min(x, x ^ b)
    return x

def rank(vs):
    basis = []
    for v in vs:
        v = reduce_(basis, v)
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    return len(basis)

def words(gen):
    ws = [0]
    for g in gen:
        ws += [w ^ g for w in ws]
    return ws  # index = coefficient vector

def marginal(ws, sign, n, A):
    mask = sum(1 << i for i in A)
    m = {}
    for i, x in enumerate(ws):
        for j, y in enumerate(ws):
            if (x ^ y) & ~mask == 0:
                key = (x & mask, y & mask)
                m[key] = m.get(key, 0) + sign[i] * sign[j]
    return {k: v for k, v in m.items() if v}

def main():
    random.seed(20261223)
    codes = strict = matrix = rejected = 0
    while codes < 2000:
        n = random.randint(2, 11)
        r = random.randint(1, min(5, n))
        gen = [random.randrange(1, 1 << n) for _ in range(r)]
        if rank(gen) < r:
            continue
        codes += 1
        ws = words(gen)
        d = min(wt(w) for w in ws if w)
        sigma = next(k for k in range(n + 1)
                     if rank([w for w in ws if wt(w) <= k]) == r)
        # a nonzero functional f on coefficients is a hyperplane and also a character
        rel = {f: min(wt(ws[i]) for i in range(1 << r) if wt(i & f) % 2)
               for f in range(1, 1 << r)}
        assert max(rel.values()) == sigma >= d
        twists = lambda k: [f for f in rel if rel[f] > k]
        assert twists(sigma - 1) and not twists(sigma)
        strict += sigma > d
        rejected += bool(twists(sigma - 1))
        if n <= 6:
            f = twists(sigma - 1)[0]
            one = [1] * len(ws)
            chi = [-1 if wt(i & f) % 2 else 1 for i in range(len(ws))]
            same = lambda k: all(marginal(ws, one, n, A) == marginal(ws, chi, n, A)
                                 for A in combinations(range(n), k))
            assert same(sigma - 1) and not same(sigma)
            matrix += 1
    assert rejected == codes
    print(f"codes {codes}; sigma > d in {strict}; exact marginal matrices {matrix}; "
          f"negative control rejected {rejected}/{codes}")

main()
