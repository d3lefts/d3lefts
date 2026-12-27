"""Check Corollary 6.6 over F_2. Standard library only. Run with python3 -I.
Betti data come from the Koszul complex of the ideal. Independently test
top cycles of the full independence complex by parity enumeration.
"""
from itertools import combinations, product


def rank_mod_two(columns):
    """Column elimination using symmetric differences of sets of row indices."""
    pivots = {}
    for c in columns:
        while c:
            row = min(c)
            if row not in pivots:
                pivots[row] = c
                break
            c = c ^ pivots[row]
    return len(pivots)


def koszul(n, edges):
    # In squarefree degree S the wedge Q has coefficient the monomial
    # on S minus Q. This belongs to J exactly when that complement
    # contains a generator. At p=0 we retain the empty wedge.
    generators = [sum(1 << v for v in edge) for edge in edges]
    inside = [any(a & g == g for g in generators) for a in range(1 << n)]
    support = set()
    for s in range(1, 1 << n):
        if not inside[s]:
            continue
        k = s.bit_count()
        basis = [[] for _ in range(k + 1)]
        q = s
        while True:
            if inside[s ^ q]:
                basis[q.bit_count()].append(q)
            if q == 0:
                break
            q = (q - 1) & s
        ranks = [0] * (k + 2)
        for p in range(1, k + 1):
            columns = [{q ^ (1 << v) for v in range(n) if (q >> v) & 1}
                       for q in basis[p]]
            assert all(c.issubset(basis[p-1]) for c in columns)
            ranks[p] = rank_mod_two(columns)
        for p, layer in enumerate(basis):
            b = len(layer) - ranks[p] - ranks[p+1]
            assert b >= 0
            if b:
                support.add((p, tuple(i for i in range(n) if (s >> i) & 1)))
    assert {S for p, S in support if p == 0} == {tuple(sorted(e)) for e in edges}
    return support


def highest_cycles(n, edges):
    # Deliberately avoid linear elimination here. A top-dimensional chain
    # is a cycle iff every ridge occurs an even number of times.
    forbidden = [set(e) for e in edges]
    for a in range(n, -1, -1):
        faces = [f for f in combinations(range(n), a)
                 if all(not e.issubset(f) for e in forbidden)]
        if faces:
            break
    if a == 0:
        assert faces == [()]
        return a, True  # augmented H_{-1} of {empty}
    ridges = [set(combinations(f, a - 1)) for f in faces]
    for length in range(1, len(faces) + 1):
        for chain in combinations(ridges, length):
            boundary = set()
            for r in chain:
                boundary.symmetric_difference_update(r)
            if not boundary:
                return a, True
    return a, False


def compare(n, edges):
    a, top = highest_cycles(n, edges)
    terms = koszul(n, edges)
    saturated = 0
    for t in product((1, 2), repeat=n):
        lower = max(sum(t[v] for v in S) - p for p, S in terms)
        scan = 1 + a + sum(x - 1 for x in t)
        assert lower <= scan
        assert (lower == scan) == top, (edges, t, lower, scan, a, top)
        saturated += int(lower == scan)
    return a, top, saturated, terms


def controls():
    # Every vertex forbidden individually and an augmented degree -1 class.
    assert compare(3, [(0,), (1,), (2,)])[:3] == (0, True, 8)
    # Three isolated points in the independence complex. A proper support
    # can tie with the full support when an omitted quota equals one.
    a, top, hits, terms = compare(3, [(0,1), (1,2), (0,2)])
    assert (a, top, hits) == (1, True, 8)
    assert (0, (0,1)) in terms and (1, (0,1,2)) in terms
    assert 2 - 0 == 3 - 1 == 1 + a
    # Path: no top class. A scan estimate of three can exceed a cost of two.
    a, top, hits, terms = compare(4, [(0,1), (1,2), (2,3)])
    assert (a, top, hits) == (2, False, 0)
    assert max(len(s) - p for p, s in terms) == 2
    # A missing vertex from the generators gives a cone.
    assert compare(3, [(0,1)])[:3] == (2, False, 0)
    facets = ('123','124','135','146','156','236','245','256','345','346')
    missing = [tuple(i for i in range(6) if str(i+1) not in f) for f in facets]
    assert compare(6, missing)[:3] == (3, True, 64)
    print('PASS controls for degrees -1 and 0, proper tie, path, cone and six vertices')


def main():
    assert __debug__
    controls()
    all_pairs = list(combinations(range(5), 2))
    graphs = top_graphs = hit_rows = 0
    for size in range(1, len(all_pairs)+1):
        for edges in combinations(all_pairs, size):
            _, top, count, _ = compare(5, edges)
            graphs += 1
            top_graphs += int(top)
            hit_rows += count
    print('PASS graphs', graphs, 'top graphs', top_graphs, 'quotas per graph', 32,
          'comparisons', 32*graphs, 'saturated rows', hit_rows,
          'strict rows', 32*graphs-hit_rows, 'disagreements', 0)
    assert (graphs, top_graphs, hit_rows) == (1023, 98, 3136)


if __name__ == '__main__':
    main()
