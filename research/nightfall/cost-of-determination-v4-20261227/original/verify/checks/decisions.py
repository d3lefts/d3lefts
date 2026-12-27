"""Exhaust the nine labels using bit masks. Reconstruct the grid from its forbidden regions."""
from collections import Counter
from itertools import combinations, permutations, product

def mask(q):
    return sum(1 << i for i in q)

def nine():
    # Label i has bit i-1. Rebuild the long rows by scanning six-sets.
    rows = [31, 227]
    for e in range(512):
        if e.bit_count() == 6 and all(r & ~e for r in (31, 227)):
            rows.append(e)
    assert len(set(rows)) == len(rows) == 78
    for q in (1, 5):
        failures = {s: tuple(i for i,e in enumerate(rows) if (s & e).bit_count() < q)
                    for s in range(512)}
        good = [s for s in failures if not failures[s]]
        c = min(s.bit_count() for s in good)
        cheap = [s for s in failures if s.bit_count() < c]
        if q == 1:
            forced = {failures[s][0] for s in cheap if len(failures[s]) == 1}
            assert len(forced) == 78 and len(good) == 380 and c == 4
            print('q=1 accepted', len(good), 'cost', c, 'private constraints', len(forced))
            continue
        accept = [sum(1 << s for s in failures if i not in failures[s]) for i in range(78)]
        low = sum(1 << s for s in cheap)
        exact = sum(1 << s for s in good)
        assert all(a & low for a in accept)
        prices, complete, wrong = [], [], Counter()
        pairs = list(combinations(range(78),2))
        for i,j in pairs:
            passing = accept[i] & accept[j]
            if not passing & low:
                prices.append((i,j))
                wrong[(passing ^ exact).bit_count()] += 1
            if passing == exact:
                complete.append((i,j))
        intersections = [(i,j) for i,j in pairs if (rows[i] & rows[j]).bit_count()==2]
        assert prices == intersections and len(prices) == 19
        assert complete == [(0,1)] and good == [255,511] and c == 8
        assert wrong == {0:1, 3:18}
        print('q=5 accepted', len(good), 'cost', c, 'pairs', len(pairs),
              'price proofs', len(prices), 'complete',len(complete))
        print('false acceptances per price proof', sorted(wrong.items()))

def square():
    forbidden = [511 ^ mask(3*i+j for i,j in enumerate(w)) for w in permutations(range(3))]
    rect = [mask(3*r+c for r,c in product(range(3),repeat=2) if r!=i and c!=j)
            for i,j in product(range(3),repeat=2)]
    catalog = [s for s in range(512) if not any(s & x == x for x in forbidden)]
    hits = sorted((sum(s & x == x for x in rect) for s in catalog), reverse=True)
    assert Counter(hits) == {3:24, 0:328, 1:126}
    capacity = [sum(hits[:n])//9 for n in range(479)]
    allow = [(a*b,a,b) for a in range(1,479) for b in range(a,479)
             if a*capacity[b]>=65 and b*capacity[a]>=65]
    assert min(allow)[0] == 216
    minima = [(a,b) for x,a,b in allow if x==216]
    assert minima == [(9,24),(12,18)]
    small = [min(b for _,i,b in allow if a==i) for a in range(3,15)]
    assert small == [150,105,69,51,42,33,24,22,22,18,17,17]
    print('eligible local regions', len(catalog), 'capacity table', small)
    triples = []
    for transpose in (0,1):
        def index(i,j):
            return 3*j+i if transpose else 3*i+j
        for h in [-1,0,1,2]:
            triples.append([mask(index(i,j) for i,j in product(range(3),repeat=2)
                                 if i!=omit or j==h) for omit in range(3)])
    assert len(set(sum(triples,[]))) == 24
    def parallel(regions):
        return (all(sum(x&r==r for x in regions)==1 for r in rect)
                and all(x in catalog for x in regions))
    for a,b in minima:
        blocks = [[(l[i],r[(i+h)%3]) for i in range(3)]
                  for l in triples[:a//3] for r in triples[:b//3] for h in range(3)]
        assert len(blocks)==72 and len(set(sum(blocks,[])))==216
        assert all(parallel(l) and parallel(r) for l,r in (zip(*v) for v in blocks))
        assert set(sum(blocks,[])) == set(product(sum(triples[:a//3],[]),sum(triples[:b//3],[])))
        print('menus', a,b,'product', a*b, 'disjoint triples',len(blocks))

if __name__ == '__main__':
    nine()
    square()

