# Five-grid boundary: stronger necessary 3,159-pair bound

Independent research supplement, 2026-12-27. This concerns the six remaining boundary demands following the [interior 4,374-pair proof](https://github.com/d3lefts/d3lefts/tree/eb232d47bf9c194ea32324c988c9e11e5ec3af41/research/nightfall/edition22-priority-audit-20261227) and the [terminal exact 2,673-pair proof](https://github.com/d3lefts/d3lefts/tree/91547d5336422839aee0e14e8e4c65afe9c32590/research/nightfall/edition23-terminal-tier-20261227).

## Local finite theorem

For a strength-two ternary covering array A on five columns with exactly 11 or 12 distinct words, write a cell for the set of words with given symbols in two designated positions.

- A is coverable by at most eight two-coordinate cells.
- At least eleven different words of A each have a singleton cell (a cell meeting A in that word alone). Hence there exist at least eleven mutually disjoint, nonempty cell intersections.

The 11-row result is exhaustively certified by `check_11.py`: all 240 normalized candidates had minimum cell-cover size six and all eleven words had singleton cells. The 12-row result is exhaustively certified by `check_12.cpp`: 6,241,604 normalized candidates in three first-column frequency classes, all had a greedy cell cover of size ≤8, all had ≥11 singleton words. Counts include representatives that may be equivalent under further symmetries; they are not counts of isomorphism types.

### Why the finite enumeration is complete

Each symbol must occur at least three times in each column, by strength two. For 11 rows the first-column frequencies, after relabeling, are (5,3,3) or (4,4,3); for 12 rows the possibilities are (6,3,3), (5,4,3), (4,4,4). Sort that column into blocks. Each other column contains all three symbols in each block. Relabel that column's symbols so the last block uses symbols in first-occurrence order (012 if length three). Choose one other column; permute rows within the first and second blocks to make its entries increasing there. This leaves the last block unchanged. Enumerate all surviving second-column choices satisfying this canonical restriction. The remaining three columns form a clique with that column in the graph of all candidates where edges mean that all nine paired symbols occur. Enumerating the remaining three in increasing index order is exhaustive. The 12-row code excludes duplicate rows, as the slice is a set. It calculates the singleton bitmask by union over all ten projections, and explicitly constructs greedy covers as a sequence of cells. The checks are only integer enumeration, not approximate optimization or a sample.

## Consequence for the manuscript's price model

Retain Edition 22's small-weight minimal-row characterization and count distinct unit-price physical reports. Let L=319488 and H=1323008. Every price certificate W at an interior tier-two demand must meet all tier-two boxes, so each fixed-x slice W_x is a strength-two covering array. We already know it contains at least eleven distinct words. Suppose some slice has only eleven or twelve words.

- At q=L+r with 1≤r≤4, buy all earlier-tier reports, then add r copies of a complete pair-cell partition in every other slice (nine labels per copy). In the deficient slice instead use r copies of its ≤8-cell cover of W_x. All retained witnesses receive at least q hits; at least r reports are saved relative to the known optimum P(q). Label copies are distinct: for each orientation with all x fixed, each chosen pair of y axes has 14²·4³=12,544 physical parallel classes. Thus W cannot certify the price.
- At q=H−d with d=1 or 2, start from all through tier two. In every other slice remove d copies of the nine-cell partition. In the deficient slice remove d copies of eleven distinct singleton cells, one per distinct word. Each retained witness loses at most d hits, but the menu deletes 9·243·d+2d physical labels, more than the 9·243·d allowed by the true price P(q). Again W cannot certify the price.

Consequently every slice has ≥13 words at all six unresolved demands, and the bounds are now

    3159 = 13·243 ≤ h_price ≤ 4374
    q ∈ {319489,319490,319491,319492,1323006,1323007}.

The earlier interior and terminal exact results remain unchanged. This strengthens the previous lower bound 2,673, but does **not** establish the exact value of these six demands. No fresh Lean or global priority claim.

## Reproduction

`python3 check_11.py` and `g++ -std=c++20 -O3 check_12.cpp -o check12 && ./check12` (all assertions enabled). The 11-row execution time may vary. All reported candidates are exhaustive after the stated symmetry normalization. No MILP optimizer, external library, internet or sampled inputs required.
