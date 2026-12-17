#!/usr/bin/env python3
"""Second, independently written checker for a 15-bit state automaton (row 49a).

Algorithm (different from the C checker, which uses ternary lookup tables):
binary tries per edge and a memoised simultaneous descent over three tries that
counts compatible word triples (no coordinate with exactly two ones).

Checks the hypotheses of the walk lemma (Kirschenman / Du framework):
  (H1) R symmetric, R(i,i,i) for all i;
  (H2) for every ordered triple of non-empty edges (i,a),(j,b),(k,c) with R(i,j,k):
       if some compatible word triple exists then R(a,b,c), and if a=b=c then
       i=j=k and the only compatible triples are (x,x,x);
  (H3) start/end bits: first bit 0 for state 0, 1 for state 1; final bit 1 for
       state 0, 0 for state 1 (complement), checked as in the Lean file;
then prints the matrix and the exact characteristic data used by rate.py.
Standard library only. Usage: python3 -I check2.py AUTOMATON.txt
"""
import sys
from functools import lru_cache

B = 15


def read(path):
    tok = open(path).read().split()
    p = 0
    n = int(tok[p]); p += 1
    na = int(tok[p]); p += 1
    R = set()
    for _ in range(na):
        R.add((int(tok[p]), int(tok[p+1]), int(tok[p+2]))); p += 3
    ne = int(tok[p]); p += 1
    E = {}
    for _ in range(ne):
        i, a, c = int(tok[p]), int(tok[p+1]), int(tok[p+2]); p += 3
        ws = [int(t) for t in tok[p:p+c]]; p += c
        assert len(set(ws)) == c, "duplicate word"
        assert all(0 <= w < 2**B for w in ws)
        assert (i, a) not in E
        E[(i, a)] = ws
    assert p == len(tok)
    return n, R, E


def trie(words):
    # node = (child0, child1); leaf = 'L'; empty = None. LSB first.
    def build(ws, d):
        if not ws:
            return None
        if d == B:
            return 'L'
        return (build([w for w in ws if not (w >> d) & 1], d + 1),
                build([w for w in ws if (w >> d) & 1], d + 1))
    return build(sorted(words), 0)


PATS = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]  # bit patterns with no two ones exactly


def count3(t1, t2, t3):
    """number of (x,y,z) in t1 x t2 x t3 with no coordinate having exactly two ones,
    and number of those with x=y=z (diagonal)."""
    memo = {}

    def go(a, b, c):
        if a is None or b is None or c is None:
            return (0, 0)
        if a == 'L':
            return (1, 1)
        key = (id(a), id(b), id(c))
        if key in memo:
            return memo[key]
        tot = 0; dg = 0
        for (p, q, r) in PATS:
            s, d = go(a[p], b[q], c[r])
            tot += s
            if p == q == r:
                dg += d
        memo[key] = (tot, dg)
        return memo[key]
    return go(t1, t2, t3)


def main():
    n, R, E = read(sys.argv[1])
    S = range(n)
    # H1
    for (i, j, k) in list(R):
        for perm in [(i, k, j), (j, i, k), (j, k, i), (k, i, j), (k, j, i)]:
            assert perm in R, ("R not symmetric", (i, j, k))
    for i in S:
        assert (i, i, i) in R, ("diag", i)
    # H3: first bits: state0 -> set {} , state1 -> {pt}. compatible triples of first bits:
    # three 1-point sets with no coordinate having exactly two ones -> (0,0,0),(0,0,1)-perms,(1,1,1)
    for t in [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1)]:
        assert t in R, ("first bit triple not allowed", t)
    # last bits: state 0 -> {pt}, state 1 -> {}; Strong requires: allowed source triples with
    # compatible last bits must be all equal. last bits (1,0,0)-perms are compatible -> (0,1,1) perms forbidden
    for t in [(0, 1, 1), (1, 0, 1), (1, 1, 0)]:
        assert t not in R, ("last bit triple allowed", t)
    # (0,0,1) last bits (1,1,0): two ones -> incompatible, fine.
    T = {e: trie(ws) for e, ws in E.items()}
    edges = sorted(E)
    nviol = 0; nchk = 0
    for x1 in range(len(edges)):
      for x2 in range(x1, len(edges)):
        for x3 in range(x2, len(edges)):
                (i, a), (j, b), (k, c) = edges[x1], edges[x2], edges[x3]
                if (i, j, k) not in R:
                    continue
                tot, dg = count3(T[(i, a)], T[(j, b)], T[(k, c)])
                nchk += 1
                if tot == 0:
                    continue
                ok = (a, b, c) in R
                if a == b == c:
                    if not (i == j == k):
                        ok = False
                    elif tot != dg:  # same edge: only diagonal triples allowed
                        ok = False
                if not ok:
                    nviol += 1
                    if nviol < 10:
                        print("VIOLATION", (i, a), (j, b), (k, c), tot)
    # same-edge diagonal count sanity: count3(T,T,T) diag should equal |E|
    for e in edges:
        tot, dg = count3(T[e], T[e], T[e])
        assert dg == len(E[e])
    M = [[len(E.get((i, a), [])) for a in S] for i in S]
    print("states", n, "allowed", len(R), "edges", len(edges), "words", sum(map(len, E.values())))
    print("ordered edge triples with allowed sources checked:", nchk)
    print("violations:", nviol)
    print("M =", M)
    sys.exit(1 if nviol else 0)


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
