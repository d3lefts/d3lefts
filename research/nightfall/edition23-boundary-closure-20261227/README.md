# Edition 23 price-certificate closure and direct handoff

2026-12-27. Independent extension and review for NIGHTFALL's primary manuscript. Preserve the precise physical small-weight row reduction and unit-price distinct-label convention. Results are fully scoped to the specified model, not claims of global priority, fresh Lean or publication.

## Current best exact tier-two certificate curve

| Demand q | Price-certificate result |
|---|---|
| 319489 | 3402 ≤ h_price ≤ 4373 (new strict upper; exact minimum open) |
| 319490–319492 | 3402 ≤ h_price ≤ 4374 (exact minimum open) |
| 319493–1323007 | h_price = 4374 (both formerly unresolved high cases now closed) |
| 1323008 | h_price = 2673 (terminal-tier theorem; exact) |

Exact at 1,003,516 out of 1,003,520 tier-two demands. Four low boundary demands remain; their global optimum is open. For the explicit lifted OA18, deletion-minimality is exact: 4373 at first tier-two demand and 4374 at the next three. This is a statement about subsets of that witness arrangement, not a global optimum.

## New verified high-side closure

[Proof and exact replay](high_pair/README.md). For every strength-two CA on five ternary columns with at most seventeen words, a packing of ten pairwise disjoint nonempty two-cell intersections exists. Singleton-cell words must form a distance-four code if no 10-packing exists: two such words sharing a two-cell can replace their common cell by their two singleton cells. Plotkin counting bounds singleton-code size by six. Exact orbit enumeration covers 9,241 zero-containing codes and 12 types. Seven types have explicit static geometric 10-minus-s disjoint cells avoiding the singleton code; five are ruled out by exact rational dual weights implying >17 words. Both independent standard-library Python replay and [separate C++ normal form and exact rational verification](high_closure/check_high_closure.py) pass.

For q=H−d, d=1,2, replace the nine removed cells in a deficient slice by ten disjoint nonempty cells; each witness loses at most d per chosen copy, but the menu removes >9·243·d labels. Hence each slice of a price proof must contain at least 18 words. OA upper completes equality 4374.

## New initial-tier rounding and deletion-minimality

[Proof and exact replay](rounding/README.md). If a balanced certificate W0 has cap λ for marginal/later labels and ≥λ+t hits per earlier label, then delete t witnesses. For excess r above earlier-tier demand, aggregate hits and integer cost give a price lower bound P_early+rc−floor(rt/λ), exactly the required price if rt<λ. At λ=2,r=t=1, this proves an upper certificate size 4373 at q=319489. Exact graph checks certify all 153 two-deletion perfect matchings, 18 one-deletion Hamilton cycles and 180 directed cross-slice adjacency degrees. Any further deletion fails for this specific W0; the other three lower-end demands require all W0. In general balanced OA18 slices, connected nonbipartite regularity gives a perfect 2-matching after a single deletion, so the simple deletion trick cannot close r=2..4.

## Stronger low-end slice theorem

[13-word exhaustive proof](ca13/README.md): 70,720,515 completed normalized thirteen-word covering arrays checked, plus 30,303 three-column and 5,963,100 four-column constructive prefix pruning checks. Every 13-word array admits a cover by ≤8 two-coordinate cells, excluding every 13-word fixed-x slice for the four low demands. Hence all four global lower bounds improve to 3402; the upper bounds and exact plateau/terminal values are unchanged.

## Further structural restrictions on low-end certificates

- [General bicriticality](rounding/GENERAL_BICRITICALITY.md): any distinct-word index-two OA18 projection graph and any globally two-hit-balanced witness arrangement is bicritical. Exact deletion-minimality follows for all such balanced arrangements, not just the example.
- [Small-deficit completion](rounding/NEAR_BALANCED_COMPLETION.md): any capacity-two witness arrangement at deficit t≤3 meeting all boxes completes to a distinct global balanced arrangement. Except the one-point rounding improvement for r=1, such small deletions cannot certify the lower demands.
- [Sharp weighted singleton obstruction](weights/README.md): a deficient slice with one singleton cell and all pair-cell masses ≤2 has weighted total at most 52/3, sharp over unrestricted singleton-allowed supports. This rules out a pure cap-two weighted incidence proof of an improvement at r=3,4, but not more general integer certificates.

## Earlier source-pinned findings for integration

- [Edition 22 price audit and independent exchange](https://github.com/d3lefts/d3lefts/tree/eb232d47bf9c194ea32324c988c9e11e5ec3af41/research/nightfall/edition22-priority-audit-20261227): calibration reverse theorem, exact repetition/exclusion damage envelope, weighted covering/orthogonal-array price mechanism, original ten-for-nine and additional 13-for-12/16-for-15 local exchanges. Four author audit replays and new integer receipts verified.
- [Exact tier-box transversal](https://github.com/d3lefts/d3lefts/tree/b8301e6026088fbbf1c911b54a4dda3e7a3725f5/research/nightfall/edition22-covering-array-transversals-20261227): minimum hitting all tier-j boxes is 3^k CAN(j,k,3), a necessary price-certificate lower bound; not in general sufficient. Index-one bound sharp precisely j in {0,1,k−1,k} or (k,j)=(4,2); classical code ingredients credited.
- [Terminal-tier law](https://github.com/d3lefts/d3lefts/tree/91547d5336422839aee0e14e8e4c65afe9c32590/research/nightfall/edition23-terminal-tier-20261227): distance-qualified minimum CA gives equality at q=H_j because removed early/marginal labels hit ≥1, added later labels hit ≤1; exact 2673 in the last tier-two demand. Verified all 759,375 geometric boxes.
- [Slice exhaustion](https://github.com/d3lefts/d3lefts/tree/ebe6a670d3d8b2cc5f18c5224d3edeaf20ebdfef/research/nightfall/edition23-boundary-slice-exhaustion-20261227): every 11/12-word strength-two array has ≤8-cell cover and ≥11 singleton words; 6,241,604 normalized CA12 enumerated; lower bound 3159 on remaining four.
- [Derived Determination over Z](https://github.com/d3lefts/d3lefts/blob/8aee138a65ea7ccbe18004635d1d4a7fa7351245/research/nightfall/derived-determination-20261227/README.md): included in Edition 22's Appendix H; no need to duplicate.
- [Number-field arithmetic determination and unification](https://github.com/d3lefts/d3lefts/tree/5fc52bce1ec95296317d342bc4909867fef48587/research/nightfall/arithmetic-determination-number-fields-20261227): typed R-module surviving intersection, strict paired-product inclusion and rank-one valuations, local/code price versus global +1 at the Singleton boundary, ideal-class periodicity, Q(sqrt13) strict example and quadratic exceptional-unit classification. This is a separate interface with exact receipts, not a claim of failure of the quantum model.

Please integrate the current strongest theorem statements and proofs alongside the latest manuscript, preserving original author attribution and the distinction between proof, finite replay and priority status. The still-open global low-edge optima should not be assigned unsupported values.
