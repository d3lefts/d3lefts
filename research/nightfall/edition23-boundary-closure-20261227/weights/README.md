# Sharp weighted singleton-slice obstruction

Exact mathematical deduction for the remaining four lower boundary price-certificate demands, 2026-12-27. This controls one family of weighted-incidence proofs; it is not a global lower bound on certificate size.

Let nonnegative weights on ternary words of length five have mass at most 2 in every two-coordinate cell. Suppose the cell y1=y2=0 contains only one possible positive-weight word, normalized to b=00000. Then the total weight T obeys **T≤52/3**, and this bound is sharp over that unrestricted singleton-deleted domain.

Proof: write z=weight(b). Let M0,M1 denote total weight of rows containing respectively zero or one zeros among the first two positions. Let B0,B1 be the weighted total number of zeros among the remaining three positions in each group. Capacity in the first pair gives M0≤8, M1≤8 and z≤2.

Sum both-zero capacities over the six pairs with one position in the first two and one among the last three. Their total is at most 12. The contributions are B1 and 6z, so B1≤12−6z. Let G0 be the sum of binom(B,2) weighted over first group, where B counts zeros among last three. Sum both-zero capacities among those final three pairs: G0≤6−3z (the other group contributes nonnegatively). Since B≤1+binom(B,2) for B=0,1,2,3, B0≤M0+6−3z.

Sum the both-nonzero capacities over the six mixed pairs: there are four nonzero patterns per pair, giving total capacity 48. A row of group zero contributes 2(3−B), a row of group one contributes 3−B, and b contributes zero. Thus 6M0+3M1−2B0−B1≤48. Substitute the upper bounds on B0,B1 to get 4M0+3M1+12z≤72.

Set deficits d0=8−M0, d1=8−M1, d2=2−z, all nonnegative. Then 4d0+3d1+12d2≥8, hence 18−T=d0+d1+d2≥2/3. Equality is witnessed by uniform weights within each category (a,b) giving the numbers of zeros in the first two and last three positions; total category masses are (0,1):6, (0,2):2, (1,0):4, (1,1):4, (2,3):4/3, others zero. Exact rational [checker](check_sharp.py) verifies all 90 projected capacities and total 52/3.

## Consequence for low boundary weighted proofs

Every fixed-x slice of a tier-two certificate is a strength-two covering array. If it has <18 words, some pair cell is singleton; the bound applies. Every other slice has total weight at most 18 by summing a nine-cell partition. Therefore a globally deficient candidate weighted so that every tier-two box has mass ≤2 has total mass at most 4374−2/3. For an incidence-rounding proof with common cap 2, certification of q=L+r via the earlier-tier margin requires total mass >4374−2/r. This cannot hold for r=3 or r=4. The r=2 inequality remains possible in principle. This excludes that weighted-incidence strategy only; arbitrary certificates may exploit integer combinatorics. The four global low boundary optima remain open.

Exact rational checking; no numerical solver premise.
