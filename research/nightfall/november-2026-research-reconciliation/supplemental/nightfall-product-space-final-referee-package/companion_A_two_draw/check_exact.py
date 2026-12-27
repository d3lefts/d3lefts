#!/usr/bin/env python3
"""Independent exact finite test of weighted two-draw inequality.

Only Python standard library. Checks variable laws, nontrivial multi-symbol
Boolean functions, genuinely point-dependent feasible fractional rows, and
nonuniform coordinate weights. This is NOT a proof for all product spaces.
"""
import itertools
import json
import random
from fractions import Fraction as F
from pathlib import Path

rng = random.Random(20261110)
REPORT = {"seed": 20261110, "engine": "fractions.Fraction", "checks": 0,
          "crossing_pairs": 0, "failures": 0, "dictator_equalities": 0}

def product(seq):
    r = F(1)
    for v in seq: r *= v
    return r

def run(shape, law, bits, rows, weights):
    points = list(itertools.product(*(range(k) for k in shape)))
    measure = {x: product(law[i][x[i]] for i in range(len(shape))) for x in points}
    g = dict(zip(points, bits))
    left = F(0)
    right = F(0)
    for x in points:
        for y in points:
            if g[x] == 1 and g[y] == 0:
                denom = sum((weights[i] * rows[x][i] * rows[y][i] for i in range(len(shape)) if x[i] != y[i]), F(0))
                assert denom > 0, (shape, x, y, denom)
                left += measure[x] * measure[y] / denom
                REPORT['crossing_pairs'] += 1
        if g[x] == 1:
            for i in range(len(shape)):
                for symbol, prob in enumerate(law[i]):
                    yy = x[:i] + (symbol,) + x[i+1:]
                    if g[yy] == 0:
                        right += measure[x] * prob / weights[i]
    assert left <= right, (shape, str(left), str(right))
    REPORT['checks'] += 1
    return left, right

def uniform_row(points, bits, shape, x):
    # A different feasible row at each point, derived from a random positive vector.
    raw = [F(rng.randint(1, 9), rng.randint(1, 7)) for _ in shape]
    max_factor = max([F(1) / sum((raw[i] for i in range(len(shape)) if x[i] != y[i]), F(0))
                      for y, bit in zip(points, bits) if bit != bits[points.index(x)]] or [F(0)])
    return tuple(v * max_factor for v in raw)

def generate(shape):
    points = list(itertools.product(*(range(k) for k in shape)))
    laws = []
    for k in shape:
        integer_weights = [rng.randint(1, 17) for _ in range(k)]
        sm = sum(integer_weights)
        laws.append(tuple(F(v, sm) for v in integer_weights))
    bits = [rng.randrange(2) for _ in points]
    if min(bits) == max(bits): bits[0] = 1-bits[0]
    rows = {x: uniform_row(points, bits, shape, x) for x in points}
    weights = tuple(F(rng.randint(1, 9), rng.randint(1, 8)) for _ in shape)
    return points, laws, bits, rows, weights

for shape, repetitions in [((2, 2), 120), ((2, 3), 130), ((3, 3), 120), ((2, 2, 2), 100), ((2, 3, 2), 80)]:
    for _ in range(repetitions):
        points, laws, bits, rows, weights = generate(shape)
        run(shape, laws, bits, rows, weights)

# Exact equality for a nonuniform, multi-symbol dictator, canonical rows e_j.
shape = (3, 2)
points = list(itertools.product(range(3),range(2)))
law = [(F(1,10),F(2,10),F(7,10)), (F(2,7),F(5,7))]
bits = [int(x[0] == 0) for x in points]
rows = {x: (F(1), F(0)) for x in points}
for w in ((F(1),F(1)),(F(13,17),F(5,4))):
    lhs,rhs = run(shape, law, bits, rows, w)
    assert lhs == rhs, (str(lhs), str(rhs))
    REPORT['dictator_equalities'] += 1

out = Path(__file__).with_name('result.json')
out.write_text(json.dumps(REPORT, indent=2, sort_keys=True) + '\n')
print(json.dumps(REPORT, indent=2, sort_keys=True))
