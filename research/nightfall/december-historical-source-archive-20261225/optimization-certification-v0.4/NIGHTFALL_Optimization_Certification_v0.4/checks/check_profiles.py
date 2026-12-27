"""Two separate minimax objectives over every coordinate decision tree on small instances.
Run with plain python3. Bit 1 means nonzero. Independent of the supplied v0.1 program.
Only the proposed() functions and the top-level comparisons know the claimed costs.
"""
from functools import lru_cache
from itertools import product, combinations, permutations
from collections import Counter

counts = Counter()

def optimize(n, guard, scores, u):
    """Truth table of integer scores for EACH public alternative (tuple of scores).
    None denotes infeasibility. The interval test still searches all witness labels.
    """
    N = n + guard
    raw = [scores(bits) for bits in range(1 << n)]
    values = [min(row) for row in raw]
    guardbits = ((1 << guard)-1) << n
    def target(bits):
        return not (bits & guardbits) and values[bits] <= u
    full = (1 << N)-1
    # Minimal zero sets are obtained by weakening each zero in turn.
    width = max(N-b.bit_count() for b in range(1<<N) if target(b) and
                all(not target(b | (1<<j)) for j in range(N) if not b>>j & 1))
    @lru_cache(None)
    def tree(one, unknown):
        # Endpoints suffice because every witness's score is monotone in the support.
        # All completions infeasible, or all feasible with an admissible common label.
        if one & guardbits: return (-1,0)
        hi = one | unknown
        all_feasible = not hi & guardbits
        dec = -1 if not target(one) else (0 if target(hi) else N+1)
        opt = N+1
        if all_feasible and any(c <= values[one] + u for c in raw[hi]):
            opt = 0
        if dec <= 0 and opt == 0: return dec,opt
        rest = unknown
        while rest:
            b = rest & -rest
            rest ^= b
            dz, wz = tree(one, unknown ^ b)
            dn, wn = tree(one|b, unknown ^ b)
            dec = min(dec, max(dz+1 if dz >= 0 else -1, dn))
            opt = min(opt, max(wz+1, wn))
        assert dec <= N and opt <= N
        return dec,opt
    a,w = tree(0,full)
    tree.cache_clear()
    return width,a,w

def run(tag, sizes, edges, s, u, expected):
    masks = [((1 << r)-1) << sum(sizes[:i]) for i,r in enumerate(sizes)]
    def scores(bits):
        dist = [(bits & mask).bit_count() for mask in masks]
        return tuple(max(dist[i] for i in edge) for edge in edges)
    actual = optimize(sum(sizes),s,scores,u)
    assert actual == expected, (tag,sizes,edges,s,u,actual,expected)
    counts[tag] += 1

def proposed_threshold(sizes,h,s,u):
    active = sorted((r-u for r in sizes if r>u),reverse=True)
    need = max(0,h-len(sizes)+len(active))
    charge = s+need+(sum(t-1 for t in active) if need else 0)
    return (s+sum(active[:need]),charge,charge)

def gates():
    for m in range(1,5):
        for sizes in product((1,2,3),repeat=m):
            for s in range(3):
                if sum(sizes)+s>8: continue
                for u in range(max(sizes)+1):
                    for h in range(1,m+1):
                        run("order",sizes,list(combinations(range(m),h)),s,u,
                            proposed_threshold(sizes,h,s,u))
    # Two of [A or B], [C and D], [E] with all blocks of size 1 or 2.
    for sizes in product((1,2),repeat=5):
        if sum(sizes)>8: continue
        a,b,c,d,e = sizes
        edges = [(0,2,3),(1,2,3),(0,4),(1,4),(2,3,4)]
        widths = sorted((max(a,b),c+d,e))
        price = 2+(a+b-2)+(c+d-1)+(e-1)
        run("nested",sizes,edges,0,0,(sum(widths[1:]),price,price))
    # A nontrivial evaluation restriction below a nested gate.
    for sizes in [(2,)*4,(2,2,2,3)]:
        for u in (0,1):
            a,b,c,d = [r-u for r in sizes]
            price = a+b+c+d-2
            run("nested",sizes,[(0,1),(2,),(3,)],0,u,(max(a+b,c,d),price,price))

def downsets(dims):
    grid = list(product(*(range(n) for n in dims)))
    for mask in range(1,1<<len(grid)):
        D = [x for j,x in enumerate(grid) if mask>>j & 1]
        if all(y in D for x in D for y in grid if all(a<=b for a,b in zip(y,x))):
            yield D

def ferrers():
    for dims in [(2,2),(2,3),(2,2,2)]:
        starts = [sum(dims[:j]) for j in range(len(dims))]
        for D in downsets(dims):
            edges = [tuple(o+i for o,i in zip(starts,x)) for x in D]
            for sizes in product((1,2,3),repeat=sum(dims)):
                for s in range(2):
                    if sum(sizes)+s>8: continue
                    for u in range(min(sizes)):
                        t = [r-u for r in sizes]
                        w = s+max(sum(t[i] for i in E) for E in edges)
                        p = s+len(dims)+max(sum(sum(k-1 for k in t[o:i+1])
                                     for o,i in zip(starts,E)) for E in edges)
                        run("Ferrers",sizes,edges,s,u,(w,p,p))
    for sizes in ((3,2,2,2),(2,3,2,2),(2,2,3,2)):
        for u in (0,1):
            a,b,c,d = [r-u for r in sizes]
            p = a+c+max(b,d)-1
            run("Ferrers",sizes,[(0,2),(0,3),(1,2)],0,u,
                (max(a+c,a+d,b+c),p,p))
    # First child is itself the disjunction of two blocks.
    for sizes in product((1,2),repeat=5):
        if sum(sizes)>8: continue
        a,b,c,d,e = sizes
        p = a+b-1+d+max(c,e)-1
        run("composite",sizes,[(0,3),(1,3),(0,4),(1,4),(2,3)],0,0,
            (max(max(a,b)+max(d,e),c+d),p,p))

def attack():
    # All coordinate graphs on four labelled vertices, no isolated-vertex restriction.
    pairs = list(combinations(range(4),2))
    dist = Counter()
    for m in range(1,7):
        for E in combinations(pairs,m):
            result = optimize(4,0,lambda x: tuple(sum(x>>i&1 for i in a) for a in E),0)
            dist[result] += 1
            assert result[0] == 2
    assert len(dist)>1
    print("All 63 nonempty edge families on four vertices, (width,A,W):",sorted(dist.items()))
    # A graph matching and the same graph with a bridging edge.
    run("control",(1,)*4,[(0,1),(2,3)],0,0,(2,3,3))
    run("control",(1,)*4,[(0,1),(2,3),(1,2)],0,0,(2,2,2))
    # Same zero threshold on a common 3-bit domain, different exact optimization charges.
    f = optimize(3,0,lambda x:(int(bool(x & 1)),),0)
    g = optimize(3,0,lambda x:((1+(x>>1).bit_count()) if (x & 1) else 0,),0)
    assert f==(1,1,1) and g==(1,1,2)
    print("Equal thresholds on a common ambient space:",f,g)
    facets = [int("".join("1" if str(i) in t else "0" for i in range(1,7)),2)
               for t in "123 124 135 146 156 236 245 256 345 346".split()]
    for copies in (1,2):
        def scores(x):
            return tuple(((x>>(6*i)) & 63 & ~f).bit_count()
                         for i in range(copies) for f in facets)
        for u,expected in enumerate([(3,3*copies+1,3*copies+1),(2,copies+1,copies+1),
                                     (1,1,1),(0,0,0)]):
            actual = optimize(6*copies,0,scores,u)
            assert actual == expected,(copies,u,expected,actual)
            counts["projective"] += 1

def minors():
    for r in range(1,8):
        for t in range(1,r+1):
            for rows in combinations(range(r),t):
                v = 0
                for perm in permutations(range(t)):
                    term = (-1)**sum(perm[i]>perm[j] for i,j in combinations(range(t),2))
                    for b,d in zip(rows,perm): term *= b**d
                    v += term
                target = 1
                for i,j in combinations(rows,2): target *= j-i
                assert v == target and v != 0
                counts["Vandermonde"] += 1
if __name__ == "__main__":
    assert __debug__
    gates()
    ferrers()
    attack()
    minors()
    print("PASS",dict(counts))
