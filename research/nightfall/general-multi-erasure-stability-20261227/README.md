# Stability of the sharp multi-erasure proof-cost law

December 27, 2026. This establishes the structural counterpart of the [general fixed-demand sharp ratio](../general-multi-erasure-extremal-law-20261227/README.md), extending Edition 23's previously adjacent-only stability theorem. Unit-cost distinct-label rows; all rows have size at least h. All limits are for fixed positive integers q<h.

## Theorem (near-extremal sunflower rigidity)

Use C_d for the minimum d-hit purchase size, H_d for the size of a smallest row subfamily preserving C_d, B_N=binom(N,floor(N/2)), and define, for q≤s<h,

    a=s−q+1, e=h−s,
    β_s=2^(1−q)(1−2^(−a)),  γ_s=2e β_s,
    γ*=max_s γ_s.

Suppose a sequence of N-label families has (N/B_N) H_q/H_h→γ*. For **any** choice F_N of a smallest high-demand proof, f_N=|F_N|=H_h, there is a maximizing core size s_N (γ_{s_N}=γ*) and an s_N-label core D_N such that all but o(N) rows of F_N contain D_N and have pairwise disjoint remainders outside D_N. In addition,

    (h−s_N) f_N/N → 1/2,
    C_q−1=N/2+o(sqrt(N)),
    C_h/N → 1/2.

In particular the sharp ratio forces a near-sunflower structure, not just a favorable count; this holds through every fixed damage jump. The optimal physical core size is q−1 plus the maximizing effective core size in the sharp ratio law. At ties, either maximizing size may occur; no uniqueness of the actual core or sufficient condition for extremality is claimed. No assertion for q,h growing with N.

## Proof

### 1. Extract cores and use ratio equality to limit the repair budget

Use the previous general-law proof with K=C_q−1, n=N−q+1, k=K−q+1. By its initial binomial estimate, K/N→1/2, f=Θ(N), H_q=Ω(B_N). Fix ε>0. Its bounded-row sampling and disjoint-residual extraction, along a subsequence, gives a constant cutoff b, a set D=o(N), s∈{0,...,h−1}, every small row of F meeting D in at least s labels, and Ω(N) small rows meeting D in exactly s labels with disjoint residuals. Large rows (size >b) have a simultaneous h-hit purchase of size ≤2εN. Its constrained exterior-ideal estimate implies s≥q and

    H_q≤(β_s+o(1)) B_N,  f≥(1/2−2ε−o(1))N/e.

These estimates hold along any subsequence permitting extraction. Near extremality, γ* f/N≤β_s+o(1), so e f≤(γ_s/γ*)N/2+o(N)≤N/2+o(N). In particular γ_s/γ*≥1−4ε−o(1). As s belongs to a finite set, taking ε smaller than the finite strict maximizer gap forces γ_s=γ* on every extracted subsequence. If all candidates tie, this condition is vacuous.

Let L be the number of large rows, R the number of small rows meeting D in strictly more than s labels, and p the size of a maximum matching of the overlap graph on the remaining (exactly-s) small rows: two are adjacent if their nonempty residuals intersect. Begin a purchase with D and the large-row purchase. With e=h−s, at most e labels per small row complete all deficits; rows counted in R save at least one. For each disjoint pair of matched rows, choose one shared residual label and then fill deficits separately, costing at most 2e−1 labels for that pair. This remains an upper bound if these choices overlap with other selected labels. Therefore

    C_h≤|D|+2εN+e f−eL−R−p.

Since C_h≥K+1∼N/2 and e f≤N/2+o(N),

    eL+R+p≤2εN+o(N).

Remove the large rows, the rows counted by R, and the endpoints of the maximum overlap matching. A maximum matching is maximal, so all remaining residuals are pairwise disjoint, and the discarded row count is L+R+2p≤4εN+o(N). The remaining rows all meet D in exactly s labels. They have size at most b. For sufficiently small ε this still leaves Θ(N) rows.

### 2. Different cores incur a fixed exterior rank loss

Set t=q−1. Use the full-spark coordinate section L0=ker M⊂R^N of codimension t from the previous general proof; superscript labels on coordinate subspaces are used as there. If necessary enlarge D to contain at least t labels and discard the at most t remaining residuals touching the additions. Define L_D=L0∩R^D, d=dim L_D=|D|−t, n=N−t. Each remaining row E_i has s core labels S_i=E_i∩D and bounded pairwise disjoint residual blocks R_i=E_i\D; A_i=L0∩R^{S_i} has dimension a=s−t≥1.

Distinct label cores yield distinct subspaces A_i: every coordinate in S_i belongs to a t+1-subset of S_i, whose Vandermonde kernel line has full support by the full-spark property. Thus the support of A_i equals S_i, including when t=0.

As in the earlier proof, decompose L0=L_D⊕(⊕_i B_i)⊕B_rest with each B_i lifting its residual block, and L0∩R^{E_i}⊂A_i⊕B_i. For a minimal collection G of extra rows beyond F that preserves C_q, the independent private-witness blades of its rows lie in the degree-k intersection of the ideals J(A_i⊕B_i). Grade the exterior algebra by the outside monomial J. Its coefficient in degree l=k−|J| lies in J(A_i)_l whenever J misses block B_i. For one missed block the capacity is binom(d,l)−binom(d−a,l).

Now suppose there are m pairwise disjoint pairs of **row indices** (i,j) with S_i≠S_j. Each produces a pair of distinct a-dimensional subspaces A_i,A_j. For any outside monomial missing both blocks in such a pair, the coefficient is in J(A_i)∩J(A_j). Their sum equals J(A_i+A_j). If c=dim(A_i∩A_j)≤a−1, the exact degree-l intersection dimension is

    binom(d,l)−2binom(d−a,l)+binom(d−2a+c,l)
      ≤ binom(d,l)−2binom(d−a,l)+binom(d−a−1,l).

All out-of-range binomials are zero. The additional rank loss relative to the single-block cap is at least binom(d−a−1,l−1). The formula follows directly from the dimension of an ideal generated by a subspace, or by an adapted basis.

If m→∞ on a subsequence, almost every basis k-monomial misses both blocks of at least one such pair. Indeed the exceptional event touches every pair union of ≤2b outside coordinates, and these unions are disjoint. For independent Bernoulli sampling at k/n+n^(−1/3)→1/2, the probability is ≤[1−(1−p_sample)^(2b)]^m=o(1). By monotonicity and concentration above k, the uniform k-subset probability is also o(1). Hence the number of exceptional degree-k basis monomials is o(B_N). Summing the extra loss by the outside monomial grading and Vandermonde, including an error at most that exceptional count, gives

    |G|≤binom(n,k)−binom(n−a,k)−binom(n−a−1,k−1)+o(B_N).

For clarity, the error covers both the missing-pair loss on exceptional outside monomials and the entirely unrestricted coefficient spaces when all blocks are touched; each is at most the total exceptional basis count. This proof does not require simultaneous adaptation of the D basis to all cores. Using K/N→1/2, the right side is

    ≤ [β_s−2^(1−q)2^(−a−1)+o(1)] B_N.

This is a positive fixed loss independent of b and ε. Since H_q≤f+|G|, f=O(N), and e f≥(1/2−2ε−o(1)) N, it contradicts near extremality for sufficiently small ε: choose ε with 4ε less than the minimum, over the finitely many q≤s<h, of the fractional gap 2^(1−q)2^(−a−1)/β_s. 

Consequently along any such fixed-ε extracted subsequence the maximum matching of the graph joining rows with different cores stays bounded; otherwise a further subsequence has m→∞ and the contradiction applies. Delete the endpoints of a maximal such matching. All remaining rows have the same s-label core, while their residuals are still pairwise disjoint.

### 3. Quantifiers and concentration

For every δ>0 choose ε sufficiently small for the preceding inequalities, including 4ε<δ. Along any subsequence violating the existence of a maximizing core with at most δN exceptional rows, perform the fixed-ε extraction and pass to subsequences as in the general proof. The matching argument removes at most 4εN+o(N) rows (including the O(1) distinct-core exceptions), contradicting the violation. Thus a sequence of maximizing cores exists with o(N) exceptional rows. Moreover one can choose these to satisfy e_N f_N/N→1/2 using the bounds 1/2−2ε−o(1)≤e f/N≤1/2+o(1) for each fixed ε and a diagonal choice. For any such chosen maximizing-core sequence with f−o(N) good rows, one may use the diagonal construction explicitly; the theorem claims existence.

For the stronger centering conclusion, keep binom(n,k) in the original exterior rank estimate. The coefficient is 1−2^(−a)+o(1), and B_n/B_N→2^(1−q). As f≥(1/2−2ε−o(1))N/e, γ*=γ_s gives binom(n,k)/B_n≥1−4ε−o(1) along each extracted subsequence. Taking ε arbitrarily small yields binom(n,k)/B_n→1 (otherwise extract a violating subsequence); the central binomial ratio implies k−n/2=o(sqrt(n)), equivalently K−N/2=o(sqrt(N)). This follows, for instance, by writing the ratio to the central coefficient as a product of consecutive binomial ratios, bounded away from one when the deviation is at least a fixed multiple of sqrt(n).

Finally C_h≥C_q+h−q∼N/2 and the unrefined repair bound C_h≤|D|+2εN+e f≤(1/2+2ε+o(1))N imply C_h/N→1/2 by the same subsequence argument. QED.

## Verification and scope

A separate analytical reviewer checked the exact ideal-intersection dimension, full support, private witness setup, matched-pair repair, uniform/Bernoulli comparison, finite-gap choices, centering, and subsequence quantifiers, finding no substantive flaw. The standalone [checker](check.js) confirms 300 constrained exterior kernel dimension computations (146 instances with a positive extra gap, 38 attaining the finite bound), 446 exact two-core ideal-intersection dimension formulas, and 400 literal optimum/matching-repair inequalities. All use finite exact modular or integer arithmetic; they support the proof ingredients rather than prove its asymptotic conclusion. No human peer review or fresh Lean check claimed.

Direct antecedents: [Caro–Tuza 1989](https://dml.cz/handle/10338.dmlcz/701791) for critical multitransversals; [Scott–Wilmer 2021](https://people.maths.ox.ac.uk/scott/Papers/twofamilies.pdf) for exterior set-pair machinery. Sunflowers and overlap matchings themselves are classical; the additional statement is the rigidity of every near-maximal proof-cost compression across arbitrary fixed demands, including maximizing core-size phase transitions and central-binomial concentration, derived through the strict paired-core rank loss. A targeted search did not locate an identical theorem; worldwide priority remains open.
