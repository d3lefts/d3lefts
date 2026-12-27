# Sharp proof-cost compression across arbitrary fixed damage demands

December 27, 2026. Extension of [Edition 23, Theorem 20](../edition23-complete-source-20261227/) and the [earlier multi-erasure law](../multi-erasure-extremal-law-20261227/). This closes the previously unresolved general (q>1, h>q+1) leading constant by a constrained exterior-algebra rank argument.

**Consolidation scope:** this extends the adjacent-demand ratio in Edition 23, Theorem 20, but does not supersede its separate near-extremal stability theorem. Retain the latter in the adjacent case; see the [consolidation crosswalk](../2026-annual-priority-audit-20261227/CONSOLIDATION_CROSSWALK.md).

**Subsequent extension:** the [general stability theorem](../general-multi-erasure-stability-20261227/README.md) now establishes the near-extremal sunflower structure for every fixed q<h as well. The ratio proof below is preserved intact.

## Theorem

For a nonempty family of distinct subsets (rows) of an N-label universe I, each of size at least h, define C_d as the minimum number of labels meeting every row in at least d labels. Let H_d be the minimum size of a row subfamily with the same C_d. For *fixed* integers 1 ≤ q < h, put B_N = binom(N, floor(N/2)) and R_N(q,h) = max H_q/H_h over these families.

**Exact law:**

    R_N(q,h) ~ (B_N/N) 2^(1−q) max_{1≤a≤h−q} 2(h−q+1−a)(1−2^(−a)).

The same asymptotic holds if C_h−C_q=h−q, the smallest possible price increase. Equivalently, suspending the optimal one-hit construction by q−1 universally shared labels is asymptotically optimal among *all* families, not merely those with a shared core. The asymptotic is for q,h fixed before N→∞.

Example: q=2,h=6 has sharp coefficient 9/4, not the earlier lower/upper interval. For each fixed q, the maximizing effective core a changes at h−q+1=2^(a+1)+a−1. The one-step coefficient is 2^(1−q). No uniform growing-demand claim.

## 1. Extract a bounded-row disjoint-residual obstruction

Set K=C_q−1. Take F a minimum high-demand proof, f=H_h. Every K-set is infeasible, so selecting one row that it fails for each K-set excludes every cheaper purchase; so H_q≤binom(N,K), and f≥C_h/h≥(K+1)/h. Also C_h≥C_q+h−q, since deleting h−q labels from a high-feasible purchase leaves a q-feasible purchase.

Consider any sequence of catalogues with H_q/f≥c B_N/N for c>0, since vanishing normalized ratios are irrelevant to the positive leading constant. These inequalities and binomial concentration force K/N→1/2 (if K/N stays away from 1/2, the upper binomial relative to B_N is exponentially small, even multiplied by N). Thus f=Ω(N), f=O(N) and H_q=Ω(B_N).

Fix 0<ε<1/8. Pick a constant b large enough so every row of F of size >b can simultaneously be h-hit using ≤2εN labels: sample independent labels with probability ε, then repair each deficient large row by at most h additions. As f≤MN for some fixed M, the expected total ≤εN+hMN Pr(Bin(b,ε)<h)≤2εN. This is an existence bound. All other rows are called small.

Start D empty, s=0. At each stage every small row meets D at least s times. Among rows meeting D in exactly s, choose a maximal packing of pairwise disjoint nonempty residuals E\\D. If its cardinality is o(N), add the union of the residuals to D; it is o(N), and maximality raises every small row's hits to ≥s+1. On subsequences each of the finitely many stages has sublinear packing or one of size Ω(N). If all h stages were sublinear, D together with the large-row purchase would beat C_h≥K+1~N/2, a contradiction. Stop at the first linear stage, with D=o(N), s<h and ℓ=Ω(N) selected rows E_i having |E_i∩D|=s and pairwise disjoint nonempty residuals R_i=E_i\\D of size ≤b.

Every small row can be repaired from D by at most h−s labels. Consequently

    C_h ≤ |D|+(h−s)f+2εN,
    f ≥ (1/2−2ε−o(1))N/(h−s).                      (1)

This extraction is exactly the earlier multi-step method. The following rank argument replaces its weaker bound on the count of surviving purchases. In particular, mere survival does not imply the witness is indispensable.

## 2. Private-witness blades are independent

Choose G inclusion-minimal among extra rows outside F such that C_q(F∪G)=C_q. This exists, and H_q≤f+|G|. For each E∈G, deleting E permits a purchase of size <C_q, which extends to a K-set U_E. It meets all rows in F and G\\{E} at least q times, and meets E fewer than q times.

Let t=q−1, V=R^I, and take L=ker M for a t×N full-spark matrix M, for example the first t Vandermonde rows evaluated at distinct real nodes. For t=0 take L=V. For every S⊂I,

    L_S := L∩R^S,   dim L_S = max(|S|−t,0).

In particular L_S∩L_T=L_{S∩T}. Put n=N−t, k=K−t. Along the sequence above k>0, and all L_{U_E} have dimension k. Choose a nonzero top exterior blade v_E in ∧^k L_{U_E}, and a top blade w_E of L_E. Then v_E∧w_E ≠0 because the two subspaces are disjoint, whereas v_{E'}∧w_E=0 for E'≠E. Wedging any linear relation by each w_E isolates its own coefficient, so the v_E are linearly independent.

For a subspace A⊂L write J(A) for the ideal generated by A in the exterior algebra ∧L. For each high proof row E_i, every U_E meets E_i at least q times, hence L_{U_E}∩L_{E_i}≠0. Choose a basis of L_{U_E} beginning with a nonzero element of that intersection: its top blade belongs to J(L_{E_i}). Therefore

    |G| ≤ dim ( ∩_{i=1}^ℓ J(L_{E_i}) )_k.            (2)

This is the decisive strengthening over counting all admissible K-purchases.

## 3. Constrained exterior-ideal dimension bound

Enlarge D, if necessary, by at most t labels to have |D|≥t; discard any selected residual touching the new labels. At most t residuals are discarded since they were disjoint. Thus the remaining ℓ=Ω(N) rows keep their original s and residuals, while (1) remains valid for the original D. Use the enlarged D only in this rank argument.

Write L_D= L∩R^D, d=|D|−t and A_i=L∩R^{E_i∩D}; a=dim A_i=max(s−t,0). The coordinate projection L→R^{I\\D} is surjective: M restricted to D has full row rank t, so any prescribed outside vector has an inside correction. Its kernel is L_D. The image of L_{E_i} is contained in R^{R_i}, with kernel A_i. Lift a basis of this image *within* L_{E_i}; extend that image basis to one of R^{R_i} and lift the rest arbitrarily in L. The lifts span B_i of dimension |R_i|. Pairwise disjoint residuals permit simultaneous independent lifts, and a complementary lift of the remaining outside coordinates gives

    L = L_D ⊕ B_1 ⊕ ... ⊕ B_ℓ ⊕ B_rest,
    L_{E_i} ⊂ A_i ⊕ B_i.

This works also when s<t and the row projection is smaller than its residual block. Hence the right side of (2) is bounded by the degree-k dimension of the intersection of J(A_i⊕B_i).

Fix bases of the outside summands. The exterior algebra decomposes by outside monomial J, with coefficient space ∧^l L_D, l=k−|J|. Each J(A_i⊕B_i) is homogeneous for this decomposition: if J hits B_i, its coefficient is unrestricted; if J misses B_i, its coefficient belongs to the degree-l ideal generated by A_i in ∧L_D. For every J missing at least one block, choose one missed block i. Its coefficient dimension is therefore at most

    binom(d,l)−binom(d−a,l),

using a basis of L_D adapted to that A_i; no simultaneous basis for all A_i is needed. If J hits all blocks, bound the dimension by binom(d,l). Summing, Vandermonde's identity gives the explicit finite bound

    |G| ≤ binom(n,k)−binom(n−a,k)+T(n,k; |R_1|,...,|R_ℓ|),    (3)

where T counts k-subsets of an n-coordinate basis that meet each of the pairwise disjoint residual blocks. Out-of-range binomials are zero. This bound holds without assuming the cores coincide, and with no asymptotic approximation yet.

To bound T, sample each coordinate independently at p=k/n+n^(−1/3)→1/2. The event of touching all blocks is increasing; coupling by uniform random ordering and concentration of Bin(n,p) above k gives T/binom(n,k) times 1−o(1) ≤ its Bernoulli probability. The latter equals the product over i of [1−(1−p)^|R_i|], at most [1−(1−p)^b]^ℓ=o(1). Thus T=o(B_N), and for fixed a,

    binom(n−a,k)/binom(n,k) → 2^(−a).

With binom(n,k)≤B_n~2^(1−q) B_N, (3) gives

    |G| ≤ [2^(1−q)(1−2^(−a))+o(1)] B_N.            (4)

Because H_q=Ω(B_N) and f=O(N), a=0 is impossible on this sequence, hence s≥q.

## 4. Exact upper and lower match

Combine H_q≤f+|G|, (1) and (4). Let N→∞ and then ε↓0, taking the maximum over the finitely many possibilities q≤s<h. Since a=s−q+1, this yields the claimed limsup.

For completeness, the matching construction starts with demand 1 and H=h−q+1 on m=N−q+1 labels. Let a∈[1,H−1], e=H−a, K0=floor(m/2). Choose disjoint core C of size a and M0 of size K0+e. Use small rows C∪P for every e-subset P⊂M0, and dense rows I0\\U for every K0-set U meeting C. Every K0-set missing C fails a small row; every K0-set meeting C fails its own dense row, and any K0+1-set meeting C is feasible. Thus C_1=K0+1. All dense rows are indispensable at demand 1, since each one's complement meets every other row. There are binom(m,K0)−binom(m−a,K0) such rows. At demand H the small rows force all C∪M0, which also hits all dense rows at least H times. Hence C_H=K0+H, and ceil((K0+e)/e) small rows covering M0 suffice as a high proof.

Suspend by adding t=q−1 new common labels to every row. For every nonempty row subfamily and shifted demand j+t, the optimum is exactly C_j+t: purchasing all common labels gives the upper bound; omitting r common labels forces j+r hits on old labels, costing ≥C_j+r by deletion. Thus *every* subfamily preserves low and high prices exactly when it did previously. This preserves H_1 and H_H as H_q and H_h, respectively, and preserves the minimum price increase H−1=h−q. Taking m→∞, B_m/B_N→2^(1−q) and N/m→1. Optimize a, giving exactly the upper constant. QED.

## Evidence and priority

Independent analytical review by a separate NIGHTFALL reasoning session checked the generic section, private witness extension, wedge independence, lift decomposition (including s<t), outside monomial grading, error estimate, subsequences and construction. No substantive flaw identified. Not human peer review. The exact modular checker [check.js](check.js) performs 360 constrained ideal dimension computations (250 equality and 110 strict), 8,640 blade-intersection threshold checks and 484 private witness blade checks, including independence rank for each tested family. Results are finite controls over F_1009; the real-asymptotic theorem rests on the proof above, not these finite checks. No fresh Lean certification claimed.

The exterior wedge and generic codimension transform are classical Lovász/Füredi set-pair machinery. See [Scott–Wilmer, Combinatorics in the exterior algebra and the Bollobás Two Families Theorem (2021)](https://people.maths.ox.ac.uk/scott/Papers/twofamilies.pdf) and [Caro–Tuza (1989), critical multitransversals](https://dml.cz/handle/10338.dmlcz/701791). These establish antecedent set-pair bounds, exterior dimensions/projections and critical-row bounds. The new mathematical step here is the simultaneous ideal bound after bounded-row disjoint-residual extraction, which exactly corrects the earlier surviving-witness density bound and proves optimal suspension across every fixed demand jump. Targeted primary-source comparison found no identical extremal ratio theorem; comprehensive worldwide priority remains to be established. 
