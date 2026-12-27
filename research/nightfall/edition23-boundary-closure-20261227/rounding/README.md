# Initial-tier rounding slack: a strictly smaller physical-pair certificate

2026-12-27. Independent extension of Edition 22's balanced-design price proof. It improves the upper bound on the first demand of five-grid tier two; it does not settle the exact price-certificate optimum there.

## A general rounding principle

Use the finite grid price model of Edition 22, where each physical label may be bought once for unit cost and the relevant pair rows are identified by rectangle tuples. Let j be the purchased marginal tier, L=sum_{i<j}b_i and c=3^(k+j). Write E for the complete earlier-tier catalogue, P_early=|E|, r=q−L, and P(q)=P_early+rc. The complete earlier-tier menu gives exactly L reports at every tuple.

Suppose a witness set W0 of size λc has at least λ+t hits per earlier label and at most λ hits for every label at or after tier j (irrelevant labels have zero). Remove any t distinct witnesses to obtain W. Each earlier label still has at least λ hits, and later labels have at most λ.

For any candidate menu S, let D=E\S, A=S\E. Its total hits over W are at most

    L|W| − λ|D| + λ|A| = L|W| + λ(|S|−P_early).

If every witness gets q=L+r hits, then

    |S| ≥ P_early + ceil(r(λc−t)/λ)
        = P_early + rc − floor(rt/λ).

When rt<λ this is precisely P(q). Hence W certifies the full optimum even after arbitrary t witness deletions. This uses the integer cost convention; fractional purchase counts could not justify the rounding. It is a sufficient certificate construction, not a general lower bound.

## Five grids, tier two, q=319489

Use the 18-word index-two strength-two orthogonal array from the primary audit: add each trit to every coordinate of each of 00000, 00112, 01022, 01201, 02210, 02121. All ten pair projections have every ordered pair twice. Its lift W0={(x,x+a)} has 4374 witnesses. Every earlier label has 18 (tier zero) or 6 (tier one) hits, and every later/marginal label has at most two. Remove any one selected pair. Here λ=2, t=1, r=1, so the surviving 4373 witnesses certify P(q).

Thus the upper bound on the first tier-two demand is **4,373**, strictly below 4,374. With the previous [slice-count lower bound](https://github.com/d3lefts/d3lefts/tree/ebe6a670d3d8b2cc5f18c5224d3edeaf20ebdfef/research/nightfall/edition23-boundary-slice-exhaustion-20261227) this gives 3159≤h_price(319489)≤4373. The argument does not prove the upper bound is attained as a minimum. The other five unresolved demands retain their current bounds. The terminal q=1323008 optimum remains 2673 and the interior exact 4374 range is unchanged.

[Integer checker](check_rounding.py) explicitly verifies the array, all 759,375 geometric boxes before and after one witness deletion, and the exact price count. It checks incidences, while the proof covers all menus and arbitrary single deletion. Standard library only. No new Lean or independent outside review, no global priority claim.

## Exact deletion-minimality within this particular lifted array

A parallel independent examination gives the tight truncation boundary for this W0, a useful negative control. Define a graph on its witnesses; connect two when a tier-two label sees both. No such label sees a third witness because A has index two. In a fixed x-slice the graph on its 18 words joins two words if they agree in at least two coordinates. An exact integer bitmask recursion verifies:

- Every deletion of two words leaves a perfect matching on the 16 remaining words (153 cases).
- Every deletion of one word leaves a Hamiltonian 17-cycle (18 cases).
- From x to x+δe_i, δ=1 or 2, each word has exactly three neighbors: choose b_i=a_i−δ and at least two other equal difference coordinates. A physical tier-two box fixes both indices in two of those other coordinates and fixes y_i at the changed coordinate. In the remaining axes it fixes x. Thus those neighbors are genuine cross-slice edges (180 exact directed checks).

For two removed vertices in the same slice use that slice's perfect matching and use a tier-two partition in every other slice. For two deleted vertices in distinct slices, take a simple coordinate path between the two x-values. Select a cross-slice edge at each step, avoiding the removed vertex at the first endpoint, the previous incoming vertex at each internal slice, and the removed vertex at the final endpoint; degree three allows these at most two exclusions. Each path slice now has exactly two vertices unavailable to its within-slice matching (a deleted vertex or selected crossing vertices). Pair the others inside their slice. The union is a perfect matching of W0 minus the two deleted vertices. Each matching edge is a genuine box with exactly two W0 vertices, so different disjoint edges cannot be the same physical label. There are at least four distinct label-class copies of each box; repeating the matching r≤4 times is legitimate.

Buy all earlier labels and r copies of this matching. It covers all retained witnesses at total tier-two price 2186r rather than 2187r. Any subset missing at least two witnesses therefore fails to certify every one of the four low demands: the same cheaper purchase also passes a smaller subset.

For a single deleted vertex, in its slice buy the 17 edges of a Hamiltonian cycle, yielding two hits at each survivor instead of the 18 labels from two complete nine-cell partitions. Elsewhere buy two standard partitions. For r=3 add an ordinary partition; for r=4 replicate the cycle and baseline partitions. This strictly cheaper purchase refutes certification by W0 minus one for r=2,3,4. Combining with the rounding slack upper construction proves the smallest **subset of this particular W0** that certifies q=L+1 is exactly 4373, and for q=L+2,L+3,L+4 is exactly 4374. This is not a proof of the global minima; other witness configurations may do better.

The [graph checker](check_deletion_graph.py) and its [receipt](DELETION.log) verify all three finite premises via exact bitmask recursion and integer enumeration.

### General one-deletion obstruction beyond the explicit design

The team also obtained a purely mathematical proof for the r=2,3,4 negative result in any 18-word index-two strength-two ternary array on five columns with distinct words. In a fixed slice, each of the ten two-coordinate projections pairs every word with its unique other word in that cell. Use all ten matchings as a 10-regular multigraph G.

G is connected: every component is closed under every projection partner, so for each single-coordinate symbol its count in the component is even. A nonzero such count cannot equal two, because the two words in that symbol would have to pair with one another in every other coordinate, hence be identical. Nonzero counts thus are at least four, while the full array has exactly six occurrences per symbol. Each symbol belongs to only one component; all pairs of symbols in distinct coordinates occur, forcing every symbol and component to coincide. G is nonbipartite: a bipartition would yield nine words on either side (regularity), with every two-coordinate cell represented once in each side, a five-column ternary index-one OA contradicted by the elementary contrast-dimension bound (1+2*5>9).

For any nonempty independent set T in a connected nonbipartite regular multigraph, its external neighbor set is strictly larger than T: count the degree incident to T; equality would force every edge at its neighbors to return to T, making this connected graph bipartite. Consequently after removing any vertex v, every independent set T of G−v has |N(T)|≥|T|. This condition implies Hall's condition on the bipartite double cover of G−v: if any subset X failed, X\N(X) is independent with N(X\N(X)) contained in N(X)\X, also deficient. A perfect matching in the double cover is a permutation sending each vertex to a neighbor, decomposing into cycles (two-cycles use an edge twice). It supplies a degree-two cover with 17 edges on the remaining 17 vertices. Separate physical copies realize doubled edges. Thus a one-point deletion in any such balanced 18-word-slice witness arrangement permits the same cheaper purchase at r=2,3,4. This general argument uses Hall's classical theorem; the full two-deletion cross-slice result above was checked for the explicit shifted array, not asserted for every array.
