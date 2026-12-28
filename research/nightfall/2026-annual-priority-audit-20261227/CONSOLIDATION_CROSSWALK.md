# Consolidation crosswalk: proof-cost stability and quadratic influence

December 27, 2026. Companion source evidence for the fully consolidated flagship, not editorial prose for inclusion in the manuscript.

## Preserve both proof-cost theorems

**Subsequent closure:** the [general stability proof](../general-multi-erasure-stability-20261227/README.md) now extends the adjacent stability conclusion to all fixed q<h. It is a separate theorem, derived through paired-core rank loss and overlap-matching repair; both the ratio and stability conclusions belong in the final consolidation.

The [general fixed-demand law](../general-multi-erasure-extremal-law-20261227/README.md) supersedes the **ratio statement** of Edition 23, Theorem 20: for each fixed q<h,

    max H_q/H_h ~ (B_N/N) 2^(1−q) max_{1≤a≤h−q} 2(h−q+1−a)(1−2^(−a)),

even under the minimum price increase h−q. In the adjacent case h=q+1 the coefficient is 2^(1−q). Retain Edition 23's separate adjacent-demand stability proof (pp. 53–58, [source archive](../edition23-complete-source-20261227/README.md)): at asymptotic equality, all but o(N) rows of a shortest higher-demand proof have a common q-label core and pairwise disjoint remainders, with the stated fixed-q hypotheses. The new general exterior rank argument proves the ratio, not this stability conclusion for arbitrary jumps. Do not remove the adjacent stability result or infer a general stability theorem. 

## Quadratic influence: exactly what extends the literature

The defensible novelty is the degree-two variance exponent **uniform over product measures and finite alphabet sizes**, not attaining exponent two for fair bits for the first time. The normalization is I_i=(1/2) E[(f(X)−f(X with independent replacement of coordinate i))²]. For fair signs this is E[(f(x)−f(x with coordinate i flipped))²/4]. Take f in [−1,1].

- Defant, Mastyło and Pérez, [§4.1(ii), equation (50) and its conclusion, pp. 22–23](https://arxiv.org/pdf/1706.03670#page=22), explicitly obtain exponent two in variance for fair bits at fixed degree.
- Filmus, Hatami, Keller and Lifshitz, [Theorem 3.3, p. 5](https://arxiv.org/pdf/1404.3396#page=5), gives total L1 half-flip influence at most d², hence 4 for degree two. This and sharp L1 Khintchine already imply max I_i≥Var(f)²/32 for fair bits. Indeed the half-flip derivative is, in magnitude, an affine linear form in independent fair signs. Randomizing its constant term by one extra independent sign leaves the distribution of its absolute value unchanged (by symmetry of the other signs). Thus sqrt(I_i)≤sqrt(2) E|D_i f|. Parseval gives Var(f)≤sum I_i≤sqrt(max I_i) sum sqrt(I_i)≤4sqrt(2 max I_i). No new fair-bit priority or coefficient optimality claim. A separate exact integer enumeration [checker](check_fair_quadratic.js) confirms the inequality for every linear/quadratic coefficient vector in {−1,0,1} in dimensions 1–4 after affine range normalization, 59,808 cases including four constant functions. This does not verify the arbitrary-product theorem.
- Girish, Mittal, Nehoran and Raz [Proposition 4.7 and Remarks 4.4–4.5](https://arxiv.org/html/2609.35327v1#S4) compare fixed nondegenerate biased product laws and heterogeneous biases bounded away from extremes; the degree blowup depends on the smallest bias. This is not a universal bias- and alphabet-independent degree-two bound.
- For comparison with general-degree results, [Turturean v1](https://arxiv.org/abs/2611.09773v1) uses a different degree dependence/variance exponent tradeoff. Do not infer an advance in the general-degree problem from the quadratic result.

Recommended precise related-work statement: At degree two, the optimal variance exponent already known on the uniform Boolean cube is achieved for arbitrary product laws with a constant independent of both alphabet size and the coordinate laws.

The original annual report TeX remains unchanged. These source locators and proof-comparison statements support accurate reconciliation; they do not certify worldwide priority.

## New flagship: field realization boundary

The 129-page *The Cost of Determination* already incorporates the general stability law. [Rank-two threshold obstruction and exact disjoint-group rank criterion](../coverage-rank-bundling-20261227/README.md) offers a short replacement for the final paragraph of p. 124, preserving the bridge from (38.4) to Theorem 39.1. The general result is retained as companion evidence, not additional editorial material.

## v3 length audit: exact two-candidate envelope

[Proof-preserving simplification](../growing-demand-envelope-20261227/README.md) of (3.6), pp. 16–19, lets the linear-demand regimes be stated once while retaining the distinct finite, sublinear, cap, and rigidity conclusions. The original v3 proof is unchanged; no arbitrary page target.

## Compact peer-review baseline

[Archived exact 74-page Compact source and independent replay](../cost-of-determination-compact-20261227/README.md). The real v3-source comparison and full native suite passed. [Preflight](../cost-of-determination-compact-20261227/PREFLIGHT.md) verifies the existing Appendix D.1 hyperlink to Hashimoto et al. Lemma 3.4 and optionally adds formal bibliography metadata; no missing mathematical dependency found.

## v4 live peer-review baseline

[Exact 135-page v4 source custody](../cost-of-determination-v4-20261227/README.md): normalized result/proof comparison freshly passed, all computational evidence byte-identical to independently replayed Compact. No page cap. [Scoped §§21–23 check](../cost-of-determination-v4-20261227/SCOPED_REFEREE.md) retains the field bridge, clarifies erasures and individual missed-mode witnesses; no end-to-end verdict.

## v5 live baseline and internal referee audit

[Exact v5 source, 144 pages, and standalone referee evidence](../cost-of-determination-v5-20261228/README.md) supersedes v4 as the intended revision target. All 110 prior numbered entries retained and fresh extensions and referee audit passed. [Independent preflight](../cost-of-determination-v5-20261228/INDEPENDENT_PREFLIGHT.md) confirms the closed-slice mean-zero correction and exact 32-label maxima, plus the optimal higher-proof row shape. No manuscript rewrite or publication initiated.

## Volume I, revision 4 · 28 December 2026

[The frozen 229-page volume](../cost-of-determination-volume-i-r4-20261228/README.md) preserves the PDF, the separate companion archive and its [complete source tree](../cost-of-determination-volume-i-r4-20261228/original/). The earlier v4 and v5 entries above refer to preliminary manuscripts. The volume has its own revision sequence. Appendix G identifies the finite checks and their scope.
