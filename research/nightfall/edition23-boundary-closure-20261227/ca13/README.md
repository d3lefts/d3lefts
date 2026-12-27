# Exact 13-word slice exhaustion for the low tier-two boundaries

Independent finite extension, 2026-12-27. Every distinct-word ternary strength-two covering array on five columns with thirteen words has a cover by at most eight two-coordinate cells. Combined with the earlier exact 11/12-word slice exhaustion, it raises the global necessary price-certificate lower bound to **14·243=3,402** on the four remaining low demands.

## Completeness and exact algorithm

The first-column symbol counts are at least three. Up to relabeling these are (7,3,3), (6,4,3), (5,5,3), (5,4,4). Order the first column into blocks; enumerate every candidate other column containing all symbols in each block. Relabel its symbols so its last block's first-occurrence order is 0,1,2. Make the second column increasing within each first-column block by row permutations preserving the first column. Next make the third increasing within each common first/second-column group; and make the fourth increasing within each common first/second/third-column group. At each step the common groups within the last first-column block are contiguous by the preceding sortedness restrictions. The independent relabeling of new columns by first occurrences of their last block is preserved when such a group is sorted: new symbols within the group appear in increasing label order. This proves those restrictions are lossless. The fifth column ranges over all normalized candidates without further ordering. All surviving columns are joined as cliques by the condition that each pair of columns realizes all nine ordered symbol pairs.

Crucial acceleration: if either three-column or four-column prefix already covers all thirteen row indices with at most eight cells, every extension is covered by the same cells, regardless of its remaining columns. This pruning is **constructive** rather than inferred from a heuristic failure: a greedy loop selects actual cells, subtracts their row-bit masks, and only prunes once the remaining mask is zero with ≤8 selections. If no prefix exhibits this property, enumerate the compatible completions, discard duplicate full rows, and check all cells. Greedy full-cover failure (≥9) invokes an exact integer dynamic program over all subsets of row indices. No such failure leaves an uncovered candidate.

The C++ implementation checks cell membership by exact integer bit intersections, with bitset graph adjacency and OpenMP parallelization. It requires no external solver. [Full-run result lines](CHECK13.log):

- 30,303 normalized three-column prefixes and 5,963,100 four-column prefixes certified by actual covers, safely pruning every descendant.
- 70,720,515 complete normalized thirteen-word candidates checked after prefix pruning; all had covers of size 5–8.
- Multiple normalized representatives of a single isomorphism class may occur. These are exhaustive procedure counts, not distinct equivalence-class counts.

Run `g++ -std=c++20 -O3 -fopenmp check_13.cpp -o check13 && ./check13`; one may supply a first-column pattern (733, 643, 553, 544) for independent batches. A nonzero exit indicates failure. All assertions enabled. The checker was executed successfully over the four patterns; terminal DONE lines are retained. It is the low-side checker; inactive optional high-side diagnostic branch is not required by the proof.

## Price consequence

In Edition 22's stated finite physical pair-row model, every fixed-x slice must be a strength-two covering array. If a slice has eleven, twelve, or thirteen words, its ≤8-cell cover provides a cheap replacement for one nine-cell tier-two partition. At q=L+r, 1≤r≤4, buy all earlier-tier labels, r complete partitions in every other slice, and r copies of this ≤8-cell cover in the deficient slice. Every selected pair receives at least L+r hits, but the purchase saves at least r labels relative to the optimum P(q). Adequate distinct class copies exist (14²·4³ per shape). Thus a price certificate requires at least fourteen witnesses in **every** slice.

With the strictly smaller 4,373-pair upper at first demand and exact interior/high/terminal results, the outstanding global bounds are:

- q=319489: 3402≤h_price≤4373.
- q=319490,319491,319492: 3402≤h_price≤4374.

No exact global value is asserted for these four points. High-side endpoint closure remains exact at 4374, and the special final demand q=1323008 remains exact at 2673. No new Lean or global-priority claim.
