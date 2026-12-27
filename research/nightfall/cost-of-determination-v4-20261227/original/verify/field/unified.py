"""Finite controls for the links between the five parts. Python 3.10+, sympy."""
from itertools import combinations, product
from sympy import Matrix, symbols, expand, Poly
from collections import Counter


def span(vectors):
    rows = {0}
    for b in vectors:
        rows |= {x ^ b for x in rows}
    return rows


for L in range(1, 4):
    loc = list(product(range(1, 4), repeat=L))
    basis = list(product((0, 1), repeat=L))
    cols = [sum(1 << j for j, e in enumerate(basis) if all(
        (a >> bit) & 1 for a, bit in zip(site, e))) for site in loc]
    code = {sum((((t & c).bit_count()) & 1) << i for i, c in enumerate(cols))
            for t in range(2**(2**L))}
    words = code - {0}
    assert len(code) == 2**(2**L)
    w = Counter(x.bit_count() for x in words)
    assert min(w) == 2**L and max(w) == 2*3**(L-1)
    assert all(x & y for x, y in combinations(words, 2))
    assert span(x for x in words if x.bit_count() == 2**L) == code
    # Every complement fibre is a coset of the subgroup supported on the erasure.
    for i, j, k in combinations(range(len(cols)), 3):
        axes = sum(len(set(s)) > 1 for s in zip(loc[i], loc[j], loc[k]))
        assert ((cols[i] ^ cols[j] ^ cols[k]) == 0) == (axes == 1)
    if L < 3:
        for r in (2**L - 1, 2**L):
            biggest = 0
            for t in combinations(range(len(cols)), r):
                mask = sum(1 << i for i in t)
                counts = Counter(x & ~mask for x in code)
                biggest = max(biggest, max(counts.values()))
                assert set(counts.values()) == {sum((x & ~mask) == 0 for x in code)}
                assert (len(span(cols[i] for i in range(len(cols)) if i not in t))
                        == len(counts))
            assert biggest == (1 if r < 2**L else 2)
    print("PASS tensor", L, sorted(w.items()))
# The square graph already gives non-neighbour products through one intermediate vertex.
direct = {(x,y) for x in range(4) for y in range(4) if (x^y).bit_count() <= 1}
paths = {(x,z) for x,y in direct for a,z in direct if y == a}
assert len(direct) == 12 and len(paths) == 16 and (0,3) in paths - direct
print("PASS span and products")


def push(j, labels):
    out = Counter()
    for (a, b), val in j.items():
        if labels[a] != labels[b]:
            out[labels[a], labels[b]] += val
    return out


def gamma(j, labels):
    traffic = push({e:max(x, 0) for e, x in j.items()}, labels)
    return {e:traffic[e]-max(x,0) for e,x in push(j,labels).items()}


p, q = (0, 1, 2, 2), (0, 0, 1)
qp = tuple(q[i] for i in p)
nontrivial = 0
for values in product(range(-2,3), repeat=6):
    j = dict(zip(combinations(range(4), 2), values))
    j.update({(b,a):-x for (a,b),x in j.items()})
    a = gamma(j, qp)
    b, c = push(gamma(j, p), q), gamma(push(j,p), q)
    assert all(a[e] == b[e]+c[e] and a[e] >= 0 and a[e] == a[e[::-1]] for e in a)
    nontrivial += bool(b[0,1] and c[0,1])
assert nontrivial
print("PASS cancellation 15625, both corrections active", nontrivial)
# A finite spanning family for the highest symbols of polynomial tests on one patch.
for n in range(1, 7):
    v = Matrix([[x**j for j in range(n)] for x in range(1, n+1)])
    z = Matrix.zeros(n)
    a = Matrix.vstack(Matrix.hstack(v,z), Matrix.hstack(z,v))
    assert a.rank() == 2*n and a[:,1:].rank() == 2*n-1
    assert a[:,:n].rank() == n
print("PASS weight and cotangent ranks, missing column detected")
# Finite commutative controls for the first surviving coefficient. The paper
# proves the additional PBW descent and cube flatness required for fields.
h = symbols("h")
trials = 0
for orders in product((None,0,1,2,3),repeat=3):
    if all(k is None for k in orders):
        continue
    for energy in (False,True):
        weights = (1,5,17) if energy else (1,1,1)
        squares = [(h**j * (j+1)*h**k*(1-23*h+7*h**2))**2 * weights[j]
                   for j,k in enumerate(orders) if k is not None]
        poly = Poly(expand((1-h**2)*sum(squares)),h)
        lead, coeff = poly.terms()[-1]
        r = min(j+k for j,k in enumerate(orders) if k is not None)
        assert lead == (2*r,) and coeff == sum(
            (j+1)**2*weights[j] for j,k in enumerate(orders) if k is not None and j+k == r)
        assert coeff > 0
        trials += 1
print("PASS formal leading coefficients",trials)
# Average the classical linear action of 1/2 phi(t)^2 over an even time
# window at one frequency, by conjugating the generator with the rotation.
u, v, w = symbols("u v w", nonzero=True)
R = Matrix([[u,v/w],[-v*w,u]])
D = Matrix([[0,0],[-1,0]])
def even(m):
    return (m + m.subs(v,-v))/2
actual = even(R.adjugate()*D*R)
assert actual == Matrix([[0,v**2/w**2],[-u**2,0]])
assert actual.subs({v:0,u:1}) == D
assert actual.subs({u:0,v:1}) != D
print("PASS even window and sharp limit on one mode")
