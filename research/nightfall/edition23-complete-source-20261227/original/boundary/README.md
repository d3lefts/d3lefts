# Three questions about a price proof

The mathematical definitions are on pages 4, 9, 17–20, 37 and 53. Run from the parent directory with assertions enabled. No network or optimization solver is used. Python 3.10 or newer and g++ with C++17 suffice for this part. Use Bash and GNU utilities.

    bash replay.sh boundary

To retain the two table sets for an external check, start at the root of the unpacked source and run

    python3 boundary/small.py
    g++ -std=c++17 -O3 boundary/enumerate.cpp -o /tmp/nf23-first
    g++ -std=c++17 -O3 boundary/recount.cpp -o /tmp/nf23-second
    /tmp/nf23-first < boundary/d2.in > totals.txt 2> first.txt
    /tmp/nf23-second < boundary/d2.in > second.txt
    python3 boundary/check.py first.txt second.txt
    python3 boundary/decisions.py
    python3 boundary/star.py

## Theorem 18

Each word is its five-digit big-endian base-three integer, padded with initial zeroes. Each anchor set is canonical under independent symbol permutations in each column and row and column permutations. The order in d2.in is increasing anchor count, then lexicographic representative. The first number on a line is s. The next s numbers give the anchor words. Then come weights for cells missing every anchor, ordered by column pair i<j, then by the trits a,b, each lexicographically. There are 90−10s weights. These nonnegative integers need satisfy no optimality claim. Their only purpose is to speed up a complete enumeration. The search for useful weights used exploratory linear programming. No floating-point quantities are read by either enumeration.

The Python generator checks the anchor list and all finite parts of the cut and bridge lemmas. For group cuts it deliberately permits any internal edges, tests every assignment of anchors and inspects triples by cell bit sets. The seven-word branch also directly verifies a three-cell cover for each of the 792 possible sets after choosing the three singletons.

The first enumeration computes budget and slack on each partial table. It tests ten disjoint traces after reserving one for each anchor. The table stream is on standard error. The standard output columns give s, initial budget, recursion nodes and completed tables. The other enumeration uses residual-demand scores instead of remaining slack and chooses all the needed providers together. It streams tables to standard output. Each record ends with the negative one-based orbit number. The check rejects duplicates, compares both lists, rebuilds all the cells from tuples, checks coverage, and tries disjoint traces by either leaving out a given vertex or covering it. One should reproduce 182, 2762 and 13476 tables in orbits 9, 11 and 12. These are completions of the relaxed conditions, not inequivalent covering arrays.

The second part of check.py reconstructs the one-grid reports by their missing sites, computes projection ranges of both designs, checks the cyclic order and single-cell exchange, and verifies the exchange intervals for every r. The written proof identifies the physical rows, restricts to slices and supplies the two implications between counts and prices. No search over all purchases of 478^5 reports is required.

## Theorems 15–17

decisions.py tests the exclusion example by all received words. It also computes least maximum incidence counts directly over subset-valued receipts, then tests all small erasure patterns across competing copies of the same jump. The audit calculations in comparison/evidence include the calibration construction, all three-label profiles with values in {0,1,2}, the price-two reduction and the common-alphabet endpoint checks. Their older interior result covers a strict subinterval of Theorem 18.

## Theorem 20

star.py enumerates menus in increasing size, then treats every cheaper maximal menu as an obstruction. It also optimizes the complete proof by covering all failing menus. Forced witnesses are removed before an exact include/exclude search, pruned by the maximum number of uncovered menus any row can eliminate. A separate all-subset transform optimizes the price for every witness subset through seven labels. The script checks 45 catalogues in the main parameter range and the exceptional m=2 control outside the theorem. It reconstructs diagonal parity distributions, computes partial traces by summing weights on paired basis strings and checks the 19 score gaps in the nine-qubit example. Its output has no role in the analytic proof of the asymptotic equivalence or stability.

## Audit gates

A prior exploratory enumerator stopped as soon as all plain cells had two hits. A new word could enlarge traces, so this stopping rule cannot certify packing. Both released searches exhaust the remaining completions. The earlier counts 2396 and 12644 in the last two orbits are superseded. A first general purpose minimum-cover routine grew too quickly for the larger star examples. The released branch-and-bound search and the separate all-subset transform replace that exploratory route. Scripts are author-side checks by different algorithms, with no claim of external verification.


## Finite control for Theorem 20

Run from the root after extraction.

    python3 boundary/clutter.py > masks.txt
    python3 boundary/clutter_direct.py > sets.txt
    diff -u logs/clutter.log masks.txt
    diff -u logs/clutter_direct.log sets.txt
    sed 's/ witness.*//' masks.txt | diff -u - sets.txt

These optional checks enumerate all nonempty row antichains with every row of size at least q+1, for N = 2,3,4,5 and every feasible positive starting demand. Restricting to antichains loses no example because a redundant superset can be replaced by a contained minimal row in any price proof, at either demand. The first script uses bit masks and deletion through every subfamily. The second builds families in a different order, uses literal intersections, and branches on covering failures of maximal cheaper purchases. Counts include labeled permutations. The final column of masks.txt records one optimizer as price and proof count before and after, then the row masks.

| Labels | Maximum ratios in order of increasing q |
|---|---|
| 2 | 1 |
| 3 | 3/2, 1 |
| 4 | 3, 3/2, 1 |
| 5 | 4, 3, 3/2, 1 |

The two searches agree on all 8,516 family and demand cases in aggregate counts, optimizing ratios and numbers of ties. The same finite maxima are attained with a one-unit price increase. The leading asymptotic formula need not be an exact finite maximum. For instance at N=5, q=1, a best family has ratio 4 and the construction with m=3, n=4 has ratio 7/2. Independent code paths are part of this author-side audit. They do not substitute for outside review of the statement or proof.
