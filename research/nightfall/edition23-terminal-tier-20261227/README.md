# Terminal-tier exact certificate law and five-grid boundary closure

2026-12-27. New independently derived supplement for Edition 23. It closes one of seven remaining five-grid tier-two demands by showing **a different optimum at the boundary**, rather than extending 4,374 to it.

## Terminal-tier theorem

Use Edition 22's finite grid catalogue, small-weight minimal-pair-row reduction and distinct unit-price labels. Let B_i be the number of parallel classes of tier i and c_i=3^(k+i) the class size, and put H_j=sum_{i<=j}B_i. At q=H_j the optimal full-class menu P0 buys all labels through tier j, no later labels, and gives every rectangle tuple exactly H_j hits.

Suppose a strength-j ternary covering array A of size CAN(j,k,3) is a code with minimum distance at least k-j. Then

    h_price(k,H_j) = 3^k CAN(j,k,3).

Proof: the exact tier-j transversal argument gives the lower bound. For the upper bound lift A to W={(x,x+a): x in F_3^k, a in A}. Each tier i≤j box fixes i differences, so it meets W by coverage (complete the projection to j coordinates). Each tier i>j box fixes at least j+1 differences. At most one word of A can match, since distinct words agree in at most j coordinates. Knowing the word determines all x because each grid fixes at least one index. Thus each later label meets at most one selected tuple. A label seeing no minimal rows also meets zero.

Take any cheaper menu P, let R=P0\P and S=P\P0. Distinct unit-cost labels imply |R|>|S|. Every removed label sees at least one witness, and every added label sees at most one, so the aggregate witness hit count strictly decreases from H_j|W|. At least one selected pair fails the q requirement. Hence W is a price certificate, proving the matching upper bound. The assumption that the covering array achieves CAN is needed for equality: any such distance-qualified covering array gives an upper bound with its own size.

This uses the source's physical row-reduction hypothesis. No claim is made about arbitrary catalogues or earlier interior demands.

## Five grids, j=2: exact drop at maximum demand

Let A consist of zero, the five cyclic rotations of 01112, and their five ternary additive negatives. All ten two-coordinate projections cover all nine pairs; its 55 unordered word pairs have distances 3 (20 pairs) or 4 (35 pairs). CAN(2,5,3)=11 is classical (and independently excluded ten words in [the earlier transversal supplement](https://github.com/d3lefts/d3lefts/tree/b8301e6026088fbbf1c911b54a4dda3e7a3725f5/research/nightfall/edition22-covering-array-transversals-20261227)).

The theorem gives the exact terminal value

    q=1,323,008: minimum price-certificate size = 2,673 pairs.

The optimal purchase price there is 2,411,679,744 distinct reports. The price-certificate optimum falls from the previously established 4,374 on 319,493..1,323,005 to 2,673 at q=1,323,008; the intermediate values are not established by this argument. This is consistent with the distinction between price and complete-purchase certification. A threshold's price certificate need not be monotone with demand.

Six formerly unresolved demands remain: 319,489–319,492; 1,323,006–1,323,007. The earlier exact interior and general lower bound are unchanged. See the [Edition 22 audit and independent exchange extension](https://github.com/d3lefts/d3lefts/tree/eb232d47bf9c194ea32324c988c9e11e5ec3af41/research/nightfall/edition22-priority-audit-20261227).

## Reproducibility and attribution

Run python3 check_terminal.py (standard library). Exact enumeration checks all 759,375 actual distinct geometric boxes across all six tiers: every early or marginal box has at least one witness, every later box at most one. The covering-array construction and distances are independently replayed. The count of geometric boxes is independent of label multiplicity. Original array value and covering-array antecedents credited in the prior supplement. New result is the terminal-tier price-certificate reduction and exact boundary value, not the invention of covering arrays; no global priority, outside human review or fresh Lean proof is claimed.
