"""Exact low-rank checks and explicit witnesses for the affine squared-code lemma."""
from itertools import product
from collections import Counter
import json


def add(x, y):
    return tuple((a + b) % 5 for a, b in zip(x, y))


def negatives_orbit(x):
    return min(x, tuple((-v) % 5 for v in x))


def image(vectors, c):
    points = [c]
    for v in vectors:
        points += [add(x, v) for x in points]
    return points


def main():
    grid = list(product(range(5), repeat=2))
    proper = 0
    ruled_out = 0
    powers = [(1, 0)]
    # Represent u+v*a as an integer pair and use a^2=1-a.
    for _ in range(4):
        u, v = powers[-1]
        powers.append((v, u-v))
    for v, w in product(grid, repeat=2):
        cols = [(1, 0), (0, 1), v, w]
        points = image(cols, (0, 0))
        if len(set(points)) != 16:
            continue
        proper += 1
        counts = Counter()
        for coeffs in product((-1, 0, 1), repeat=4):
            t = tuple(sum(a*col[i] for a, col in zip(coeffs, cols)) % 5 for i in range(2))
            degree = sum(a != 0 for a in coeffs)
            counts[t, degree] += 1
        for t in grid:
            exact_weight = tuple(sum(counts[t, k]*powers[k][i] for k in range(5)) for i in range(2))
            if exact_weight != (1, 0):
                raise ValueError('constant weighted fiber')
            words = [negatives_orbit(add(t, z)) for z in points]
            if len(set(words)) == 16:
                raise ValueError('missing upper bound obstruction')
            ruled_out += 1
    sizes = []
    for r in range(1, 8):
        vecs = [tuple(s if i == j else 0 for i in range(r))
                for j in range(r) for s in ((1, 2) if j < r-1 else (1,))]
        c = tuple(int(i == r-1) for i in range(r))
        points = image(vecs, c)
        size = len(set(map(negatives_orbit, points)))
        if size != 2**(2*r-1):
            raise ValueError('lower witness')
        sizes.append(size)
    print(json.dumps({'normalized_proper_cubes_r2': proper, 'ruled_out_translations_r2': ruled_out,
                      'witness_sizes_r1_through_r7': sizes}, indent=2))


if __name__ == '__main__':
    main()
