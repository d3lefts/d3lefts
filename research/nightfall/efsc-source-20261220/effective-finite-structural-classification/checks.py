#!/usr/bin/env python3
"""Exact checks for the referee report on Effective Finite Structural Classification v1.0.

Run with Python 3.10 or later, without -O. No packages, network or input files
are required. The script checks examples and a finite reduction in an optional
referee observation. It does not replay Lean or prove the arithmetic input.
Manuscript SHA-256 b51fd955cd79d6a236214a939e026985bbe3916dc8b0ea6f8bdfbb0a192d77c4
Arithmetic source lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Downstream source d3lefts/d3lefts 40045c3e6acd1e98e42f5d22d1fd866ee3ee4382
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd

SIGN = (-1, 0, 1)
GRID = list(product(SIGN, repeat=2))


def examples():
    # Recover every rational c causing a grid collision x + cy = u + cv.
    bad = {Q(x-u, v-y) for (x, y), (u, v) in combinations(GRID, 2) if y != v}
    assert bad == {0, -1, 1, -2, 2, Q(-1, 2), Q(1, 2)}
    assert [x*x + 3*x for x in SIGN] == [-2, 0, 4]
    assert (-3)**2 + 3*(-3) == 0
    print("Rational exceptional coefficients:", ", ".join(map(str, sorted(bad))))

    def p(x, y):
        return (x, (y-x**2)*(y-x**4)*(y+3))

    def g(x, y):
        return 2*x + (y-x)*(x*y-1)

    for f in (p, g):
        assert len({f(*v) for v in GRID}) == 9
    assert [p(*v)[1] for v in GRID] == [8, 3, 0, 2, 0, 4, 8, 3, 0]
    assert [g(*v) for v in GRID] == [-2, -3, -6, 1, 0, -1, 6, 3, 2]
    print("Section 7 and referee cubic, grid images:", [p(*v) for v in GRID], [g(*v) for v in GRID])

    # Exact identities after x=T, y=T^j. Check coefficients of each Laurent
    # power after expanding independently of the factored formulas above.
    def substitute(terms, j):
        out = {}
        for a, b, c in terms:
            out[a+j*b] = out.get(a+j*b, 0) + c
        return {k: v for k, v in out.items() if v}

    p2 = [(0, 3, 1), (0, 2, 3), (2, 2, -1), (4, 2, -1),
          (2, 1, -3), (4, 1, -3), (6, 1, 1), (6, 0, 3)]
    cubic = [(1, 0, 3), (1, 2, 1), (0, 1, -1), (2, 1, -1)]
    assert substitute(p2, 2) == substitute(p2, 4) == {}
    assert substitute(cubic, 1) == substitute(cubic, -1) == {1: 2}
    print("Laurent identities: P2(T,T^2)=P2(T,T^4)=0 and G(T,T)=G(T,T^-1)=2T.")


def phase_and_roots():
    # In Q(i), label i^j by j in Z/4. On V={i} a powered solution is torsion.
    pre = [{j for j in range(4) if (n*j) % 4 == 1} for n in range(1, 5)]
    assert pre == [{1}, set(), {3}, set()]
    print("Q(i), V={i}: root indices for n=1,2,3,0 modulo 4:", pre)

    # Verify the trace-box algorithm for theta^2 + b*theta + 1 = 0.
    # Tr(1)=2, Tr(theta)=-b, Tr(theta^2)=b^2-2. Candidate z = x+y*theta.
    # Test orders up to |E| exactly instead of exponentiating by |E|!.
    # Every torsion candidate has order <= |E| since every power lies in E.
    for b, name, q in [(0, "Q(i)", 4), (1, "Q(zeta_3)", 6)]:
        B = 1
        while 1 + b*B > B*B:
            B += 1
        det = b*b-4
        E = {(Q((b*b-2)*s+b*t, det), Q(b*s+2*t, det))
             for s in range(-2, 3) for t in range(-2*B, 2*B+1)}
        roots = {}
        for x, y in E:
            u, v = 1, 0
            for k in range(1, len(E)+1):
                u, v = u*x-v*y, u*y+v*x-b*v*y
                if (u, v) == (1, 0):
                    roots[x, y] = k
                    break
        assert len(roots) == q == max(roots.values())
        print(name, "trace candidates:", len(E), "orders:", sorted(roots.values()))


def scale_check():
    # Section 3 with theta=0, minimal polynomial X, coefficients 1,3,-1,-3.
    # Only the small exponents in tau(k)=2^(2^(k*(k+1))) are evaluated.
    D, m, B = 1, 4, 1
    L = (2*B)**(2*D*D)
    H = sum(max(abs(x), 1) + 2 for x in (1, 3, -1, -3))
    t = max(D, m)
    level = lambda k: k*(k+1)
    assert (L, H, 1+L, 1+m+H) == (4, 16, 5, 21)
    assert level(t+14) == 342 > 324
    assert (2**(1+1) >= m and D <= 2**(2**level(1)))
    assert level(1+14) == 240 and level(1+5) == 42
    print("c=3: default outer tower index 342, cited index 324, optional level-1 index 240.")


def subtract(a, b):
    return tuple(x-y for x, y in zip(a, b))


def primitive(v):
    h = gcd(*v)
    if h == 0:
        return v
    if next(x for x in v if x) < 0:
        h = -h
    return tuple(x//h for x in v)


def determinant(m):
    if len(m) == 1:
        return m[0][0]
    return sum((-1)**i * x * determinant([r[:i]+r[i+1:] for r in m[1:]])
               for i, x in enumerate(m[0]))


def common_direction(rows):
    # A cofactor vector spanning the kernel of a rank-3 matrix with 4 columns.
    return primitive(tuple((-1)**j * determinant([r[:j]+r[j+1:] for r in rows])
                           for j in range(4)))


def eliminate(v, pivots):
    for i, w in pivots:
        if v[i]:
            v = primitive(tuple(w[i]*x-v[i]*y for x, y in zip(v, w)))
    return v


def row_basis(rows):
    pivots = []
    for v in rows:
        w = eliminate(v, pivots)
        if any(w):
            i = next(j for j, x in enumerate(w) if x)
            pivots.append((i, w))
    return pivots


def quadratic_audit():
    """Check the two-active-coordinate case of the optional quadratic result.

    Normalize equal phases at T=1 to 1 by scaling. Constants cancel. The
    monomials x,y,x^2,xy,y^2 on the two halves have ten linear exponent
    forms in (a,b,c,d). Equal powers impose homogeneous difference rows.
    In any given identity, choose a basis of its equality rows and complete
    it to a basis of Q^4 by coordinate rows. Removing each added row in
    turn gives one kernel direction. Together they span that equality
    kernel, so at least one is off diagonal if the original direction was.
    Passing to such a direction can merge terms but cannot break an identity.
    Therefore the following finite enumeration suffices, without a cutoff on
    the Laurent exponents. The phase reduction and one-axis cases use the
    written argument. This check uses only rational row operations.
    """
    grid = [(x, y, x*x, x*y, y*y) for x, y in GRID]
    differences = [subtract(a, b) for a, b in combinations(grid, 2)]
    monomials = [(1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    forms = [v+(0, 0) for v in monomials] + [(0, 0)+v for v in monomials]
    axes = {tuple(int(i == j) for i in range(4)) for j in range(4)}
    rows = axes | {primitive(subtract(a, b)) for a, b in combinations(forms, 2)}
    directions = {common_direction(r) for r in combinations(sorted(rows), 3)}
    directions = {v for v in directions if v[:2] != v[2:]}
    for v in sorted(directions):
        e = [sum(a*b for a, b in zip(u, v)) for u in forms]
        matrix = [tuple(int(a == t)-int(b == t) for a, b in zip(e[:5], e[5:]))
                  for t in sorted(set(e))]
        basis = row_basis(matrix)
        # A row-span inclusion gives a forced collision for every coefficient
        # vector satisfying the identity, also for vector-valued polynomials.
        assert any(not any(eliminate(w, basis)) for w in differences), (v, matrix)
    assert (len(rows), len(directions)) == (31, 506)
    print("Quadratic audit:", len(rows), "primitive rows,", len(directions),
          "off-diagonal directions, each forcing a sign-grid collision.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not disable assertions.")
    examples()
    phase_and_roots()
    scale_check()
    quadratic_audit()
    print("All checks passed.")
