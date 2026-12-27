# Threshold representation obstruction and exact coverage rank

December 27, 2026. Companion to *The Cost of Determination*, 129-page author draft delivered at 19:38 UTC, pp. 121–124, eq. (38.4) and Theorem 39.1. The saved PDF was read directly on these pages; this note does not change the original manuscript or claim a complete replay of it.

## Short insertion replacing the final warning on p. 124

A single threshold can already require bundles. Let A and B be disjoint four-label groups and pass exactly when a purchase hits both. Bundles realize the gate by Theorem 39.1. With one orthonormal paired smooth test per label, (38.4) is a nonnegative weighted coverage of singleton and two-label features (outside-catalogue endpoints only give singleton contributions). Compare a uniformly random passing pair, one label from each group, to a failing purchase chosen equally between A and B. A singleton is hit with probabilities 1/4 and 1/2, a same-group pair with 1/2 and 1/2, and a cross-group pair with 7/16 and 1, respectively. Each feature therefore has at least as much average covered weight under failure as under success. No scalar threshold can strictly separate every passing purchase from every failing one. Thus bundling is essential even for this single binary threshold in the specified orthonormal-test model, not only for realizing all values.

## Exact minimum abstract coverage rank

For pairwise disjoint nonempty groups G_j, |G_j|=m_j, and demands 1≤q_j≤m_j, consider the gate passing iff |S∩G_j|≥q_j for every j. A rank-r nonnegative coverage score has features E with |E|≤r and weights w_E≥0, and score sum_E w_E 1[S∩E≠∅]. Here r≥1 and nonempty features are sufficient. Labels outside these groups can be restricted to be absent, so they do not alter the necessary condition. Let t_j=m_j−q_j+1, u_j=min(r,t_j), and a_j=1−u_j/t_j.

**Theorem.** The gate can be separated by one threshold of a rank-r coverage score if and only if

    sum_j (1−min(r,t_j)/t_j) < 1.

Thus this determines the minimum degree of the complementary positive polynomial threshold representation. It determines an abstract coverage rank, not the number or existence of physically realizable field tests except where an actual field-model realization is proved.

**Sufficiency.** Work in missed weight (total feature weight minus covered weight). Give each u_j-subset of G_j weight 1/binom(t_j,u_j). A failing group has at least t_j absent labels and missed weight at least one. A passing purchase leaves at most t_j−1 absent per group and hence has missed weight at most sum_j binom(t_j−1,u_j)/binom(t_j,u_j)=sum_j a_j <1. This is exactly a rank-r threshold.

**Necessity.** If A=sum_j a_j≥1, choose p_j=a_j/A, so p_j≤a_j and sum p_j=1. Draw a pass by selecting q_j uniformly from each group. Independently define the failing distribution: choose a single group j with probability p_j, select q_j−1 labels uniformly there, and buy every label in the other groups. Every cross-group feature is covered in every failing purchase. For any within-group feature of size v≤r, the failure and pass missed probabilities are p_j binom(t_j,v)/binom(m_j,v) and binom(t_j−1,v)/binom(m_j,v), respectively. If v>t_j both vanish; otherwise v≤u_j, so p_j≤a_j≤1−v/t_j and the first missed probability is at most the second. Every feature therefore has no larger average missed weight, hence no smaller average covered weight, in the failing distribution. Nonnegative weighting preserves this inequality, contradicting strict separation.

Since the domain is finite, a pass/fail threshold with an equality allowed on one side can be perturbed to a separating strict threshold. Thus equality of the two expected scores still excludes representation.

## Minimal rank-two obstruction among disjoint mixed-demand gates

For rank 2 the sum is sum_j max(0,1−2/t_j), and t_j≤m_j. If the total number of labels is at most seven, at most two groups can have t_j≥3. One active summand is always less than one; two active groups contribute at most 1/3+1/2=5/6 (sizes at most three and four). Three active groups need at least nine labels. At eight labels the unique obstruction up to relabeling and ordering, among disjoint mixed-demand gates, is two four-label groups both requiring one hit: the sum is exactly one, while a 3+5 split gives 1/3+3/5<1 and larger demands only decrease it. The minimum rank is three by the theorem. In that gate the rank-three construction uses the four triples within each quartet with weight 1/4 per triple. It is an abstract representation and does not assert a single physical test of rank three.

This is not a lower bound for signed quadratic threshold functions, arbitrary nonorthogonal paired tests, or all other field models.

## Evidence and prior work

The independent [checker](check.js) used exact integer/binomial arithmetic, enumerating 2,775 ordered size/demand/rank cases for one to three groups each of size ≤4, total labels ≤9, and rank at most min(4,N). It confirmed 2,413 sufficient cases by 622,698 literal purchase classifications, and 362 impossible cases by 1,060 inside-group miss-probability comparisons. Minimum infeasible rank-two size in this domain is 8, consistent with the general analytical proof. The finite tests do not prove the unrestricted theorem.

Positive polynomial threshold representations are established terminology: [Chubarian–Joyce–Turán (2025), §6, Theorem 8](https://arxiv.org/html/2501.08297v1#S6) proves a size separation for positive versus general quadratic representations of a different monotone function; [Chakrabarty–Huang, coverage-function representation](https://doi.org/10.1137/140964072) gives background. Here complementing purchases converts missed weight to a polynomial of degree r with nonnegative monomial coefficients. The exact mixed-demand disjoint-group criterion and its application to the fixed-vacuum orthonormal-test boundary are the additional statements. Targeted literature search did not identify an equivalent exact criterion; worldwide priority remains unconfirmed.

The compact first paragraph can replace the last paragraph of p. 124 rather than lengthen the flagship. Keep the general theorem here as companion evidence unless it earns main-text space.
