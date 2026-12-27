#!/usr/bin/env python3
"""Referee checks for A Structural Theory of Finite Certification (20 Dec 2026).

Standalone Python 3.10+, no packages. Run with assertions enabled.
Input PDF SHA-256 019b35565ec6504f0aeb4228d2ec5b879346e2b43f233aabaa92b4ec8abf6d2e.
Facets below are from p. 7. No imports from the manuscript archive.
These finite checks do not prove any unrestricted decision-tree lower bound.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import gcd, prod
import sys

if not __debug__:
    sys.exit("Enable assertions by omitting -O and PYTHONOPTIMIZE.")

def bits(x):
    while x:
        low = x & -x
        yield low
        x -= low

tri = [tuple(map(int, s)) for s in "123 124 135 146 156 236 245 256 345 346".split()]
facets = [sum(1 << (v - 1) for v in f) for f in tri]
face = [any(s & f == s for f in facets) for s in range(64)]
assert all(face[x] != face[63 ^ x] for x in range(64))
missing = [s for s in range(64) if not face[s] and all(face[s ^ b] for b in bits(s))]
assert len(missing) == 10 and all(x.bit_count() == 3 for x in missing)
assert all(sum(f & e == e for f in facets) == 2 for e in range(64) if e.bit_count() == 2)

def bareiss(a):
    """Exact determinant with row pivoting and exact divisibility checks."""
    a = [row[:] for row in a]
    n = len(a)
    sign, den = 1, 1
    for k in range(n - 1):
        j = next((r for r in range(k, n) if a[r][k]), None)
        if j is None:
            return 0
        if j != k:
            a[k], a[j] = a[j], a[k]
            sign = -sign
        for r in range(k + 1, n):
            for c in range(k + 1, n):
                a[r][c], rem = divmod(a[k][k]*a[r][c] - a[r][k]*a[k][c], den)
                assert rem == 0
        den = a[k][k]
    return sign*a[-1][-1]

edges = list(combinations(range(1, 7), 2))
boundary = []
for e in edges:
    # Oriented cyclic edges of the positively ordered triangle.
    boundary.append([int(e in ((a,b),(b,c))) - int(e == (a,c)) for a,b,c in tri])
minor = [row for e,row in zip(edges,boundary) if 1 not in e]
assert bareiss(minor) == -2
print("facets",len(facets),"faces incl empty",sum(face),"minimal nonfaces",len(missing),
      "signed minor",bareiss(minor))

def rank(columns, p):
    """Sparse exact column elimination. p=0 uses primitive integer vectors."""
    pivots = {}
    for column in columns:
        v = {j: a % p for j,a in column.items() if a % p} if p else column.copy()
        while v:
            j = min(v)
            if j not in pivots:
                if p:
                    q = pow(v[j], -1, p)
                    v = {i:(a*q)%p for i,a in v.items()}
                else:
                    g = gcd(*v.values())
                    v = {i:a//g for i,a in v.items()}
                pivots[j] = v
                break
            w = pivots[j]
            t, u = v[j], w[j]
            if u != 1:
                v = {i:u*a for i,a in v.items()}
            for i,a in w.items():
                z = v.get(i,0) - t*a
                if p:
                    z %= p
                if z:
                    v[i] = z
                else:
                    v.pop(i,None)
    return len(pivots)

def cech():
    """Use all 2^10 localization slots directly, without using a nerve."""
    m = len(missing)
    universe = (1 << m) - 1
    covers, diff = [0]*(1 << m), []
    for j in range(1 << m):
        for b in bits(j):
            covers[j] |= missing[b.bit_length()-1]
        diff.append({j|b:(-1)**((j & (b-1)).bit_count()) for b in bits(universe ^ j)})
    for j, column in enumerate(diff):
        square = Counter()
        for i, c in column.items():
            assert covers[j] & ~covers[i] == 0
            for h, d in diff[i].items():
                square[h] += c*d
        assert not any(square.values())
    for p in (0,2,3):
        nonzero = []
        for support in range(64):
            spaces = [[] for _ in range(m+1)]
            for j, covered in enumerate(covers):
                if not support & ~covered:
                    spaces[j.bit_count()].append(diff[j])
            ranks = [rank(cols,p) for cols in spaces]
            assert ranks[-1] == 0
            for j, cols in enumerate(spaces):
                h = len(cols) - ranks[j-1] - ranks[j]
                assert h >= 0
                if h:
                    nonzero.append((support, j, h))
        assert max(j for s,j,h in nonzero) == (4 if p == 2 else 3)
        assert [item for item in nonzero if item[1] >= 4] == ([(63,4,1)] if p==2 else [])
        assert sum(h for s,j,h in nonzero if s.bit_count()==3 and j==3) == 10
        summary = Counter((j, h) for s,j,h in nonzero)
        print("Cech", "Q" if not p else "F"+str(p), "64 negative supports",
              "(degree, dimension): count",dict(sorted(summary.items())))

def coordinate_cost(n, ok):
    """Downward closed on nonzero supports. Ignore all rejecting completions."""
    reject = -10**6
    allowed = [ok(s) for s in range(1 << n)]
    @cache
    def visit(nonzero, unknown):
        if not allowed[nonzero]:
            return reject
        if allowed[nonzero | unknown]:
            return 0
        best = n+1
        for i in bits(unknown):
            u = unknown ^ i
            best = min(best, max(1+visit(nonzero,u), visit(nonzero|i,u)))
        return best
    result = visit(0,(1<<n)-1)
    visit.cache_clear()
    return result

def tree_checks():
    for t in (1,2):
        result = coordinate_cost(6*t,lambda s:all(face[(s>>(6*i)) & 63] for i in range(t)))
        print("coordinate-only minimax, factors",t,"cost",result)
        assert result == 4*t
    # Unordered block sizes, all partitions of 1,...,9. No simplification by blocks in minimax.
    def parts(n, lo=1):
        if n == 0:
            yield ()
        for h in range(lo,n+1):
            for rest in parts(n-h,h):
                yield (h,) + rest
    cases = 0
    for n in range(1,10):
        for sizes in parts(n):
            blocks = [((1<<r)-1)<<sum(sizes[:i]) for i,r in enumerate(sizes)]
            ans = coordinate_cost(n,lambda s:any(not s & mask for mask in blocks))
            assert ans == 1+n-len(sizes)
            cases += 1
    print("coordinate-only minimax, block sizes modulo permutations, n<=9",cases)

def reduced_betti_mod2(allowed):
    """Independent augmented simplicial chains, using XOR elimination."""
    simplices = [[m for m in range(len(allowed)) if allowed[m] and m.bit_count()==j]
                  for j in range(len(allowed).bit_length())]
    rank_down = []
    for cells in simplices:
        basis = {}
        for simplex in cells:
            column = sum(1 << (simplex ^ bit) for bit in bits(simplex))
            while column:
                row = column.bit_length()-1
                if row not in basis:
                    basis[row] = column
                    break
                column ^= basis[row]
        rank_down.append(len(basis))
    rank_down.append(0)
    reduced = [len(c)-rank_down[j]-rank_down[j+1] for j,c in enumerate(simplices)]
    assert min(reduced) >= 0
    return {j-1:b for j,b in enumerate(reduced) if b}

def disjunction():
    """Test the proposed disjunction of two copies and its polynomial equations."""
    assert reduced_betti_mod2(face) == {1:1,2:1}
    both = [face[m & 63] and face[m >> 6] for m in range(4096)]
    either = [face[m & 63] or face[m >> 6] for m in range(4096)]
    assert reduced_betti_mod2(both) == {3:1,4:2,5:1}
    assert reduced_betti_mod2(either) == {4:1,5:2,6:1}
    maximal = [m for m,y in enumerate(either)
               if y and all(not either[m|b] for b in bits(4095 ^ m))]
    assert len(maximal)==20 and {m.bit_count() for m in maximal}=={9}
    value = coordinate_cost(12, lambda m:either[m])
    assert value == 7
    for p in (0,2,3):
        polys = []
        for s in range(64):
            # Evaluate on indicator vectors. At the support size the unique
            # surviving nonface product has coefficient one on a nonface.
            polys.append([sum(j.bit_count()==i and not face[j] and (s&j)==j
                              for j in range(64)) for i in range(3,7)])
        for m in range(4096):
            convolution = [0]*7
            for i,a in enumerate(polys[m & 63]):
                for j,b in enumerate(polys[m >> 6]):
                    convolution[i+j] += a*b
            assert either[m] == all((c%p if p else c)==0 for c in convolution)
    print("two-copy OR: width 3, coordinate-only cost",value,
          "reduced F2 Betti",reduced_betti_mod2(either))
    print("two-copy OR: 4096 indicator inputs over each of Q, F2 and F3 passed")

def selectors():
    """Rational fibres. Compare the original and proposed four-output families.
    P1 = u+vX, P2 = u-v, P3 = u+v+X-2 (installed test). Tag multiplier X^2.
    Check cross-pair exceptional roots as well as regular and collapsed fibres.
    """
    checks = cross = installed = 0
    grid = list(map(Q,(-3,-2,-1,0,1,2,3))) + [Q(1,2),Q(-2,3)]
    for x in grid:
        nodes = [x**j for j in range(1,12,2)]
        den = [prod(a-b for j,b in enumerate(nodes) if j!=i) for i,a in enumerate(nodes)]
        D = prod(den)
        assert bool(D) == (x not in (-1,0,1))
        ys = sorted(set(nodes + list(map(Q,range(-2,4)))))
        base = {}
        for y in ys:
            G = prod(y-b for b in nodes)
            E = [prod(y-b for j,b in enumerate(nodes) if i!=j) *
                 prod(z for j,z in enumerate(den) if i!=j) for i in range(6)]
            T = sum((1+i//2)*e for i,e in enumerate(E))
            base[y] = (G,y*G,T,E[1::2])
            for j,a in enumerate(nodes):
                if y == a:
                    assert E == [D*int(j==i) for i in range(6)]
        for u,v in product(range(-4,5),repeat=2):
            values = (u+v*x,u-v,u+v+x-2)
            original, compact = {}, {}
            for y,(G,yG,T,Eodd) in base.items():
                H = sum(e*c for e,c in zip(Eodd,values))
                original[y] = (x,G,yG,T,H)
                compact[y] = (x,G,yG,x*x*T+H)
            if x == 2:
                assert (compact[nodes[4]]==compact[nodes[5]]) == (u+v==0)
                installed += 1
            for y,z in combinations(ys,2):
                want5 = want4 = False
                if D and y in nodes and z in nodes:
                    i,r = divmod(nodes.index(y),2)
                    j,s = divmod(nodes.index(z),2)
                    want5 = i == j and values[i] == 0
                    want4 = (i-j)*x*x + r*values[i] - s*values[j] == 0
                    cross += int(i!=j and want4)
                assert (original[y]==original[z]) == want5
                assert (compact[y]==compact[z]) == want4
                checks += 1
    assert cross > 0
    print("rational pairs per family",checks,"installed tests",installed,
          "cross-pair equalities in four-output variant",cross)

if __name__=="__main__":
    cech()
    tree_checks()
    disjunction()
    selectors()
    print("All referee checks passed.")
