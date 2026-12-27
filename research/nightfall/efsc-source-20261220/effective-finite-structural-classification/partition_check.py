#!/usr/bin/env python3
"""A second exact check of Corollary 6 in Effective Finite Structural Classification v1.1.

Run with python3 NIGHTFALL_EFSC_v1.1_partition_check.py
Tested with Python 3.12.16 and SymPy 1.14.0. Add --csv PATH for witnesses.
No network, input files or random choices. All calculations use integer matrices.
Reviewed manuscript SHA-256 2acd699e881224d43119fb33a921652de1b2b3c6a860f51a4fbed5c1dc65dfff
Archive PDF SHA-256 b1ec12cb6d021118ff320a10cc3c53bd9e8b7a7ce17d205fceb815e6a70ab07d

After the reduction on page 8, an off-diagonal identity with two active
coordinates would equate P(t^a,t^b) and P(t^c,t^d). Each side uses powers
x, y, x^2, xy, y^2, with the constant removed. This program enumerates
all partitions of the ten exponent slots, with no bounds on a,b,c,d.
It also tests the analogous four slots in the one-axis case.

For each partition, assign one unknown exponent to each block. The six
additivity equations leave a rational nullspace. If two different blocks
are forced to coincide, the exact partition is unrealizable. Otherwise
finitely many proper hyperplanes cannot fill this space over Q. Clearing
denominators gives integer labels. For a realizable off-diagonal partition,
each block gives one equation on the five polynomial coefficients.
Evaluate a basis of the resulting kernel at the sign grid. A repeated
evaluation vector forces the same pair of points to collide for every
coefficient choice satisfying the Laurent identity. The matrices are
integral, so their ranks and kernel spans are unchanged over number fields,
and the same collision works for every component of a vector map.

Two extra integer witnesses check the positive cases. An exponent tuple
realizes each pattern. A potential u on the blocks satisfies
    monomial_j(p) - monomial_j(q) = u[left_j] - u[right_j]
for every j. Thus a weighted sum of the Laurent equations gives the
collision at p,q. The finite search for tuples only verifies witnesses.
Completeness comes from the full partition enumeration.

The use of common phases, reduction to one Laurent parameter and Theorem 2
are mathematical inputs. This program does not check Lean or noncancellation.
"""
import argparse
import csv
from collections import Counter
from itertools import product
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix


def partitions(n):
    """Canonical block labels in order of first occurrence."""
    def visit(prefix, count):
        if len(prefix) == n:
            yield prefix
            return
        for k in range(count+1):
            yield from visit(prefix+(k,), max(count, k+1))
    yield from visit((), 0)


def kernel(matrix):
    # SymPy's fraction-free nullspace returns a basis as rows.
    return DomainMatrix.from_list(matrix, ZZ).nullspace().to_list()


def possible(labels, d):
    # Relations (output slot, first input, second input) within a half.
    equations = [(1, 0, 0)] if d == 1 else [(2, 0, 0), (3, 0, 1), (4, 1, 1)]
    m = len(labels)//2
    k = max(labels)+1
    matrix = []
    for offset in (0, m):
        for target, i, j in equations:
            row = [0]*k
            row[labels[offset+target]] += 1
            row[labels[offset+i]] -= 1
            row[labels[offset+j]] -= 1
            matrix.append(row)
    basis = kernel(matrix)
    # In the zero-dimensional case one block of exponent zero is admissible.
    return len({tuple(v[i] for v in basis) for i in range(k)}) == k


def forced_pair(labels, powers):
    m = len(powers)
    matrix = [[int(labels[i] == block)-int(labels[i+m] == block)
               for i in range(m)] for block in range(max(labels)+1)]
    space = kernel(matrix)
    seen = {}
    for p in product((-1, 0, 1), repeat=len(powers[0])):
        row = []
        for exps in powers:
            z = 1
            for coord, power in zip(p, exps):
                z *= coord**power
            row.append(z)
        values = tuple(sum(c*x for c, x in zip(v, row)) for v in space)
        if values in seen:
            return seen[values], p
        seen[values] = p
    return None


def example_tuples(d):
    """Realizations only. The box size is immaterial to the exhaustiveness test."""
    result = {}
    for z in product(range(-8, 9), repeat=2*d):
        if z[:d] == z[d:]:
            continue
        if d == 1:
            a, b = z
            slots = (a, 2*a, b, 2*b)
        else:
            a, b, c, e = z
            slots = (a, b, 2*a, a+b, 2*b, c, e, 2*c, c+e, 2*e)
        blocks = {}
        pattern = tuple(blocks.setdefault(t, len(blocks)) for t in slots)
        result.setdefault(pattern, z)
    return result


def potential(labels, p, q):
    """Check a row-span certificate independently of SymPy."""
    def vals(point):
        if len(point) == 1:
            return (point[0], point[0]**2)
        x, y = point
        return (x, y, x*x, x*y, y*y)

    if p == q:
        raise RuntimeError("A witness must consist of distinct points")
    m = len(labels)//2
    edges = list(zip(labels[:m], labels[m:], (x-y for x, y in zip(vals(p), vals(q)))))
    neighbors = [[] for _ in range(max(labels)+1)]
    for left, right, delta in edges:
        neighbors[left].append((right, -delta))
        neighbors[right].append((left, delta))
    u = [None]*len(neighbors)
    for start in range(len(u)):
        if u[start] is not None:
            continue
        u[start] = 0
        stack = [start]
        while stack:
            node = stack.pop()
            for v, offset in neighbors[node]:
                if u[v] is None:
                    u[v] = u[node] + offset
                    stack.append(v)
    if any(u[i]-u[j] != delta for i, j, delta in edges):
        raise RuntimeError(f"Invalid grid witness for {labels}")
    return tuple(u)


def audit(d, writer):
    powers = [(1,), (2,)] if d == 1 else [(1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    m = len(powers)
    counts = Counter()
    examples = example_tuples(d)
    for labels in partitions(2*m):
        counts["total"] += 1
        if not possible(labels, d):
            counts["infeasible"] += 1
            continue
        if labels[:d] == labels[m:m+d]:
            counts["diagonal"] += 1
            continue
        pair = forced_pair(labels, powers)
        if pair is None:
            raise RuntimeError(f"No forced grid collision for {labels}")
        weights = potential(labels, *pair)
        if labels not in examples:
            raise RuntimeError(f"No integer realization found in the witness box for {labels}")
        realization = examples.pop(labels)
        counts["forced"] += 1
        if writer is not None:
            writer.writerow([d, "-".join(map(str, labels)), *pair, realization, weights])
    if examples:
        raise RuntimeError("A realized pattern is missing from the exhaustive test")
    if counts["total"] != {1: 15, 2: 115975}[d]:
        raise RuntimeError("Partition count disagrees with the Bell number")
    print(f"Active coordinates {d}: {counts['total']} partitions, "
          f"{counts['infeasible']} infeasible, {counts['diagonal']} diagonal, "
          f"{counts['forced']} off diagonal, all with a forced collision. "
          "Integer realizations and collision certificates checked.")
    return counts


def cubic_control():
    # A genuine identity for which the grid is separated must fail the
    # forced-pair test. Use the exponents (1,1) and (1,-1) from Proposition 5.
    if len({2*x+(y-x)*(x*y-1) for x,y in product((-1, 0, 1), repeat=2)}) != 9:
        raise RuntimeError("The cubic fails to separate the grid")
    powers = [(1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (2, 1), (1, 2)]
    labels = tuple(a*x + b*y for a,b in [(1, 1), (1, -1)] for x,y in powers)
    indices = {v: i for i, v in enumerate(sorted(set(labels)))}
    if forced_pair(tuple(indices[v] for v in labels), powers) is not None:
        raise RuntimeError("The cubic obstruction was incorrectly excluded")
    print("Cubic control: its Laurent identity does not force a grid collision.")


def main():
    parser = argparse.ArgumentParser(description="Check the exponent partitions of Corollary 6.")
    parser.add_argument("--csv", help="Write off-diagonal patterns and their witness pairs to a new file.")
    args = parser.parse_args()
    cubic_control()
    if args.csv is None:
        for d in (1, 2):
            audit(d, None)
    else:
        with open(args.csv, "x", newline="", encoding="utf-8") as f:
            writer = csv.writer(f)
            writer.writerow(["active_coordinates", "block_labels", "first_grid_point", "second_grid_point",
                             "exponents", "block_weights"])
            for d in (1, 2):
                audit(d, writer)


if __name__ == "__main__":
    main()
