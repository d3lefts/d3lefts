# A two-sided, source-defined, transcript-adaptive measure of classical observation cost

**NIGHTFALL research note v0.2, 1 December 2026.** Research owner: Devin J. Wright. Drafted with Claude.

**Supersedes:** `STATEMENT.md` (Conjecture U, v0.1) in this directory.
**Answers the specification in:** `../structural_information/TASK_AWARE_TRANSCRIPT_REPRESENTATIONS_20261121.md` (PR #987).

**Status.**
* Lemmas I, D and S have short written proofs. These are not yet independently reviewed or in Lean.
* Theorem 1 (soundness) is a composition of existing results, each with its own certification status, listed per rule.
* Conjecture CI is open.
* The global priority check is based on searches and abstracts only (§6); no full text was read.

## 0. Problem (#987, restated with formal gates)

**Data.**
* A finite coordinate set ι and finite alphabet α.
* A source ν, an arbitrary probability mass function on α^ι. Correlations and singular support are allowed.
* A target class ℱ_d: [0,1]-valued functions of interaction degree ≤ d. Every T-query acceptance probability lies in ℱ_{2T}.
* A tolerance τ.

**Cost.** Obs_d(ν, τ) is the least worst-case depth n such that every f ∈ ℱ_d has a deterministic adaptive coordinate-query tree of depth ≤ n with E_ν(f − t)² ≤ τ. The tree may depend on f. By Yao's principle, distributional deterministic cost equals randomized cost up to constants.

**Required measure (gates G1–G6 of #987).** κ(ν, d, τ) must satisfy:
* **G1 sufficiency:** Obs ≤ poly(d/τ) · (1 + κ).
* **G2 conditional flexibility:** κ may adapt to an observed transcript, using only queried values.
* **G3 early stopping:** κ may stop once the class is resolved, without reconstructing the source.
* **G4 noncircularity:** κ is defined from ν and d only. It never references the optimal tree depth or a particular f.
* **G5 calibration:** κ must give O(√N) on Simon and must be cheap on duplicated bits and even parity. It must be consistent with Forrelation hardness.
* **G6 certification path.**

**Two-sidedness** additionally requires a matching source-defined lower measure. §3 supplies one, and Conjecture CI (§4) asserts that the two measures agree up to polynomial factors.

## 1. Upper measure κ_cert: the certificate closure

A **certificate** for (ν, d, τ, n) is a finite tree built from the following rules. It never looks at a target f. Its cost is the worst-case number of queries charged.

| Rule | Condition at a node with posterior law ν_h | Charged cost | Source and status |
|---|---|---|---|
| **R0 restriction** | query coordinate j; recurse on each answer, with mass-weighted tolerances | 1 + max over children | elementary (G2) |
| **L0 resolved** | every f ∈ ℱ_d has Var_{ν_h} f ≤ τ_h | 0 | elementary (G3) |
| **L1 Wyner** | none | ⌈A(d, τ)(1 + C_W(ν_h))⌉ | `route1_wyner_general`, Lean (PR #970) |
| **L2 exact shadow** | ν′ agrees with ν_h on all marginals of order ≤ max(2d, d+n); then any leaf for ν′ | that leaf's cost n | #988 Thm 1 + Thm 3; finite core Lean (`LocalMomentRisk`) |
| **L3 spectral shadow** | reference Q (any law, not necessarily product) with ν_h ≪ Q; low-degree likelihood-ratio discrepancy Λ_K(ν_h‖Q), K = max(2d, d+q) | Q's cost q, adding risk ≤ Λ_K/2 (constant 1/2 sharp) | `ROUTE1_SPECTRAL_RISK_SIMON_20261122.md` Thm S1, paper; level-wise form: `UPSTREAM_DIMENSION_CONTROLLED_TRANSFER` Thm 3 |
| **L9 density-dominated mixture** | fixed block partition with κ-query block decoders; ν_P ≤ R·Q, Q an M-component block-product mixture | poly(d, 1/ε, 1/δ)·R·(1 + ln M)·κ | `QUERY_AWARE_DOMINATED_ROUTE1_SIMON_20261121.md` Thm 1 (built on Lean Route 1); singular laws: `2026-11-universal-law-transfer` |
| **L10 separator** | observed separator S of size s; given S, the residual blocks (size ≤ k) are independent | s + k·min(m, ⌈4C₂B²/η⌉), degree 2 | `2026-11-dependent-observability/SEPARATOR_Q2_STATE_READS_20261113.md` Thm A, paper; matching state-read lower bound in the same note |
| **L11 spectral gap** | binary law with heat-bath Poincaré gap γ, conditional variance ≥ v, Dobrushin-type response L | product Q2 cost × poly(L, 1/v, 1/γ), degree 2 | `2026-11-dq2/DQ2_GENERAL_SPECTRAL_GAP_V4.md`, paper; scalar steps Lean |
| **L12 product mixture** | ν_h is a mixture of M product laws | polylog(M)·poly(d, 1/ε, 1/δ) | `mixture_aa/ROUTE1_PROOF_20261119.md` (M-free fooling key lemma), paper |
| **L13 injective labels** | labels injective rather than iid; degree-k tests | product cost, adding error ≤ π²(k−1)³/(6A) | `ROUTE1_PAID_SIMON_INJECTION_20261122.md` (Zhandry), paper |
| **L4 block product** | ν_h is a product of independent blocks of size ≤ s | O(s d⁷/τ^{3/2}) | correlation-stable-aa two-scale block theorem, paper over a Lean import |
| **R1 representation** | ν_h has an exact query-local representation (b, r); recurse on the latent law at degree b·d | r × latent cost | Wyner paper, latent theorem |
| **L5 fiber** | ν_h is a binary row source with primitive fiber multiplicities (M, B) | O((√B + √M)²/(ε²δ)) at T = 2; O(L^{d−1}/(ε²δ)) for tensor rows | two-query criterion, paper; *Nullity* v4.0, Lean |
| **L6 generic** | none (T-query targets only) | O(N^{1−1/(2T)}) on N coordinates | Aaronson–Ambainis 2015, *Forrelation* (external) |
| **L8 access coupling** | a coupling π of ν_h with a reference Q whose clean-path mismatch E max_i η_i(Y) = η̄ | Q-cost q, valid if δ₀ + (q + π²d²/(2u)) η̄ ≤ δ | `ROUTE1_ACCESS_COUPLING_20261122.md` eq. (1), paper; rows from `product_row_bound`, Lean |
| **L7 completion** | supp ν_h treated as a promise; a completion with bounded total influence and fractional certificate cost | poly(classical adversary) | Huffstutler–Miloschewsky–Podder (external); repo stationary-completion note |

**Definition.** κ_cert(ν, d, τ) is the least n such that a certificate of cost ≤ n exists.

**Theorem 1 (soundness, G1).** Obs_d(ν, τ) ≤ κ_cert(ν, d, τ).

*Proof.* Induct on the certificate.
* R0: query x_j and use the child trees. The mean-square error is the mass-weighted average of the children's errors.
* L0: output the posterior mean.
* Each other leaf: its cited theorem produces, for any f ∈ ℱ_d, a tree within the stated cost.
* L2, L3: transfer the reference tree's risk by #988 (exact) or by the level-wise theorem (approximate).
* R1: compose with the recovery trees; this costs a factor r.

Probability-form leaves convert to mean-square error via mse ≤ ε² + δ after clipping to [0,1]. ∎

**G4.** Every rule is structural and charged, and no rule mentions a target f or an optimal depth. κ_cert is therefore a property of (ν, d, τ) alone.

**How this resolves #987 Alternative C.** After a Simon collision, s is known, but a particular acceptance polynomial can still depend on the unseen labels. Rule R1 handles this. Entries x and x⊕s carry one shared label, so the posterior has an exact representation with b = r = 1 onto independent pair-labels. L4 (or L1 with C_W = 0) then simulates f. No full-table reconstruction is needed.

## 2. Simon calibration of κ_cert (G5)

Let N = 2^n. Query the deterministic difference cover A ∪ B of size 2^⌈n/2⌉ + 2^⌊n/2⌋ − 1 (#987). Its pairwise differences cover every nonzero s, so a collision occurs on every branch. Each branch then ends in R1 followed by L4, with blocks of size 1, at cost poly(d/τ). So

> κ_cert(Simon_N, d, τ) ≤ O(√N) + poly(d/τ).

With d = 2T = O(n) for Simon's algorithm, the second term is poly(n).

## 3. Lower measure κ_info: three source-defined lemmas

Let W be any latent variable jointly distributed with X ~ ν. Call h : W → [0,1] **η-realizable at degree d** if some f ∈ ℱ_d satisfies E(f − h(W))² ≤ η.

**Hereditary information rate.** For j ≥ 1, let ρ_j(W) be the maximum of I(W; X_i | X_A = a), over all coordinates i and all partial assignments a of positive mass on sets A with |A| ≤ j − 1. This depends on ν and W only.

**Lemma I (information rate).** Suppose h is η-realizable at degree d and Obs_d(ν, τ) ≤ q. Then

> Σ_{j ≤ q} ρ_j(W) ≥ 2 (Var h(W) − (√τ + √η)²)   (nats).

*Proof.*
1. Take the tree t for the realizing f, with transcript Y. Minkowski gives E(h − t)² ≤ (√τ + √η)².
2. Since t is Y-measurable, E(h − t)² ≥ E Var(h | Y) = Var h − Var E[h | Y].
3. For h ∈ [0,1], |E[h | Y=y] − E h| ≤ TV(P_{W|y}, P_W). Pinsker then gives Var E[h | Y] ≤ E D(P_{W|Y} ‖ P_W)/2 = I(W; Y)/2.
4. By the chain rule along the adaptive transcript, I(W; Y) = Σ_j E I(W; X_{i_j} | Y_{<j}). Each term is at most ρ_j. ∎

**Lemma D (dimension / counting).** Suppose X is a function of W, and W is uniform on a set S of size 2^k. Suppose further that every Boolean h on S is η-realizable at degree d, with (√τ + √η)² < 1/16. Then

> Obs_d(ν, τ) ≥ log_{|α|}(|S| / (6 (log₂|ι| + 1))).

*Proof.*
1. A depth-q tree is fixed by its node labels and leaf bits. There are at most (2|ι|)^{|α|^q} such trees.
2. Its output is a function of W.
3. For a uniformly random h, a fixed tree attains error ≤ 1/4 with probability at most e^{−|S|/8}, by Hoeffding.
4. A union bound leaves some h that no shallow tree approximates within 1/4. But rounding a tree with E(h − t)² ≤ (√τ + √η)² gives a Boolean tree with error ≤ 4(√τ + √η)² < 1/4, a contradiction. ∎

(Theorem L in `../secant-annihilator-duality/STATEMENT.md` is the subspace case. It is a sharper averaging argument, but uses standard ingredients.)

**Lemma S (spectral; classical technique).** Let ν be uniform on F_2^m with parity-type queries. Then for every f,

> 2^{Obs} ≥ (Var f − τ) / (2 max_{z≠0} |f̂(z)|),

because a depth-q parity tree has Fourier ℓ₁ norm ≤ 2^q. This is the known "large Fourier 1-norm is necessary for hardness" principle.

**Definition.** κ_info(ν, d, τ) is the largest q for which some latent W and some η-realizable h force Obs ≥ q, through any of Lemmas I, D or S. By construction κ_info ≤ Obs. It is defined from ν, d and τ only.

**Simon calibration of κ_info.** Take W = s, and let the history contain j − 1 queries with no collision. The new answer collides with probability p ≈ (j−1)/N and then reveals s (≤ log N nats). Otherwise it removes about j shifts, and label values carry no information about s. So ρ_j ≤ p(log N + O(1)). Simon's algorithm with T = O(n) realizes h(s) = s₁ with η = 2^{−Ω(n)}. Lemma I then gives

> q²(log N + O(1)) / (2(N − q²)) ≥ 2(1/4 − o(1)), i.e. κ_info(Simon_N) = Ω(√(N / log N)).

Together with §2, **Simon is calibrated two-sidedly, up to a √log N factor**, by one general lemma and one general certificate calculus.

**Hadamard / Bernstein–Vazirani calibration.** Take W = s|_U, and let BV realize every Boolean h. Lemma D gives κ_info ≥ k − O(log m). R0 on a basis followed by L0 gives κ_cert ≤ k. **Calibrated.**

## 4. The unifying conjecture

**Conjecture CI (certificate–information duality).** There exist a polynomial P and a constant c such that, for every finite source ν, degree d and tolerance τ ∈ (0, 1],

> κ_cert(ν, d, τ) ≤ P(d, 1/τ) · (1 + κ_info(ν, d, τ / P(d, 1/τ)))^c.

Since κ_info ≤ Obs ≤ κ_cert, the conjecture is equivalent to the claim that the source-defined, transcript-adaptive structural certificate cost and the source-defined information/dimension cost both equal true classical observation cost, up to polynomial factors. Each certificate rule is one NIGHTFALL upper-bound mechanism, and each lemma is one hardness mechanism. **The conjecture says these mechanisms are jointly complete.**

**How CI can fail.** CI can fail in two ways:
* **(a) A missing certificate rule:** κ_cert ≫ Obs. The tensor characters were this failure for v0.1; rule L5 now covers them.
* **(b) A missing hardness mechanism:** Obs ≫ κ_info. For Forrelation, Lemma I with a *maximum* over histories may be loose, so a typical-history version of ρ_j may be required.

## 5. Calibration ledger

| Source family | κ_cert (rule) | κ_info (lemma) | Obs (known) | Status |
|---|---|---|---|---|
| Product laws | poly (L1 or L4) | ≥ 0 | poly (AA) | ✓ |
| Duplicated independent bits | poly (R1 → L4) | — | poly | ✓ |
| Even parity / parity camouflage | poly (L2, uniform shadow) | — | poly | ✓ |
| Hamming slices, biased products | poly(d, 1/ε, 1/δ, 1/a) (L8 → product; Thm SL) | — | poly (Girish et al. + AA) | ✓ closed (§8.1) |
| Pairwise-sum rows {e_i, e_i+e_j} | poly (R1 → L4) | — | poly | ✓ |
| Tensor characters, depth L | poly(L) (L5, Lean) | ≤ poly(L) | poly(L) | ✓ upper; tightness of exponent d−1 open |
| Hadamard / BV, dimension k | k (R0) | k − O(log m) (D) | Θ(k) | ✓ two-sided |
| Simon, N = 2^n, d = O(n) | O(√N) + poly(n) (R0 → R1 → L4) | Ω(√(N/log N)) (I) | Θ(√N) | ✓ two-sided up to √log N |
| Forrelation (50/50 mixture), T = 1 | O(√N) (L6) | Ω(√(N/log N)) (I″ + typical rate, given AA-bias) | Θ̃(√N) | ✓ conditional on the imported AA-bias estimate (§8.2) |
| Coset mixtures, rank-paid | poly via R0 on S_L then ? | — | upper known | **test** (a) |
| Sparsified Forrelation (Wyner-sharp family, #1182) | O(C_W) (L1) | target Ω(C_W) via Lemma I″ | Θ(C_W) | **test**: the lower side of CI on a published family |
| Separator sources (degree 2) | L10 | state-read lower bound (repo) | matching order | ✓ two-sided (repo) |

## 6. Global priority check: opportunities that strengthen the theory

The searches were run on 1 Dec 2026. Abstracts and snippets only; full texts not read. The fetch tool could not reach arxiv.org from the session.

1. **No located work defines a two-sided measure for classical simulation under arbitrary correlated sources.** Recent work treats uniform inputs, biased products and Hamming slices (Girish et al., arXiv:2609.35327), parallel or low-round algorithms on most inputs (Blanc–Docter–Strassle–Tan, arXiv:2608.19158), nonadaptive algorithms (arXiv:2609.05201), and the AA proofs (arXiv:2611.09773, 2611.11626, 2611.12795). Searches for correlated or non-product treatments found none. This is the opening for CI, pending full-text confirmation.
2. **Strengthening: completion framework, now rule L7.** Huffstutler–Miloschewsky–Podder prove AA via completions with total influence and fractional certificates bounded by the *classical adversary* measure, building on arXiv:2603.29256, "From Promises to Totality". A source support is a promise, so completion supplies a promise-general leaf. The classical adversary is also a lower-bound measure, so it is a candidate fourth lemma for κ_info. *Caveat:* certificate-type measures have the certificate barrier. Simon has certificate size 2 but cost √N, so the adversary alone cannot replace Lemma I.
3. **Strengthening: round-parametrized leaves.** The parallel result, t^{O(r²)} for r-round algorithms, can replace poly(d) in L1, L4 and L6 when targets come from r-round algorithms. This stratifies CI by adaptivity rounds, matching the adaptivity theme of the phase-retrieval and quadratic-influence papers.
4. **Strengthening: quantum side.** Ben-David–Ebtehaj (arXiv:2610.06835) characterize *distributional quantum* query complexity, via a Gram-matrix / state-conversion formulation. Combined with CI, this yields a candidate complete criterion for distributional quantum advantage: classical cost κ_cert ≍ κ_info against quantum cost given by their characterization, both at the same source. This is the "speedup requires structure" question posed for arbitrary sources.
5. **New calibration target: Hamming slices.** These are correlated, non-product laws for which AA-type simulability is now a theorem by Girish et al.'s equivalence together with the AA proofs. CI requires κ_cert(slice) = poly. This is an external check of rule L3.
6. **Known techniques that must be credited rather than claimed:**
   * Lemma S (Fourier ℓ₁; cf. arXiv:1612.08070);
   * the counting in Lemma D;
   * Pinsker and the chain rule in Lemma I;
   * Yao's principle;
   * the generic O(N^{1−1/2T}) simulation (Aaronson–Ambainis).

   **The claimed contribution is the two measures, the soundness composition and Conjecture CI.**

## 8. Closing the two open tests (1 Dec 2026)

### 8.1 Hamming slices: closed

**Theorem SL.** Let ν = ν_{n,w} be uniform on the weight-w strings in {0,1}^n, with p = w/n and a = min(p, 1−p) > 0. Then for every f ∈ ℱ_d and every ε, δ ∈ (0, 1), some deterministic tree estimates f within ε with failure probability ≤ δ, using at most

> max(q₀, N₀) queries, where q₀ = ⌈384 π⁶ d⁶ / (ε³ δ^{5/2})⌉ and N₀ = (q₀ + π²d²/ε)² / (a² δ²).

This is poly(d, 1/ε, 1/δ, 1/a). So κ_cert(slice) is polynomial, via rule L8 followed by the product leaf. This matches the shape of the Girish–Mittal–Nehoran–Raz overhead (polynomial in 1/a).

*Proof.*
1. **Coupling.** Draw Y ~ μ_p, the product law. If v = |Y| > w, flip a uniformly random (v−w)-subset of Y's ones; if v < w, flip a uniformly random (w−v)-subset of its zeros. Call the result X. By exchangeability, X is uniform on the slice.
2. **Mismatch bound.** Given Y = y, the per-coordinate mismatch is η_i(y) = |v−w|/v on ones when v > w, and |v−w|/(n−v) on zeros when v < w. Hence max_i η_i(y) ≤ |v−w|/(a n), and E max_i η_i(Y) ≤ E|V − pn|/(a n) ≤ √(p(1−p)/n)/a.
3. **Reference simulator.** For μ_p, the certified mass-independent product simulator (`ProductSimulation.simulation_degree`) at accuracy ε/2 and failure probability δ/2 has depth q₀.
4. **Transfer.** Rows of total weight ≤ π²d²/2 exist at every point (`product_row_bound`, Lean). Access-coupling bound (1), with u = ε/2, gives failure probability on the slice of at most δ/2 + (q₀ + π²d²/ε) √(p(1−p)/n)/a. This is ≤ δ once n ≥ N₀, using 4p(1−p) ≤ 1. For smaller n, query all n coordinates. ∎

**Checks.** `check_slice_coupling.py` verifies exactly, for every n ≤ 12 and 0 < w < n, in rational arithmetic: X is uniform on the slice; the pointwise bound max_i η_i(y) ≤ |v−w|/(a n) holds; and the E max η bound holds.

**Note.** Multislices (type classes over a finite alphabet) admit the same recolouring coupling. That extension is not written here.

### 8.2 Forrelation: closed conditionally on one imported estimate

**Lemma I″ (mean-gap information bound; source-defined, no concentration needed).** Let W be uniform on {0, 1}, and let f ∈ ℱ_d have mean gap Δ = E[f | W=1] − E[f | W=0]. Suppose a depth-q tree t has E(f − t)² ≤ τ. Then, with Y the transcript,

> I(W; Y) ≥ (Δ − 2√(2τ))² / 2.

*Proof.*
1. Clip t to [0,1]. Since each W-component carries weight 1/2, E[(f − t)² | W=w] ≤ 2τ, so E[t | W=1] − E[t | W=0] ≥ Δ − 2√(2τ).
2. Since t ∈ [0,1] is Y-measurable, that gap is at most TV(P_{Y|1}, P_{Y|0}).
3. That TV is at most TV(P_{Y|1}, P_Y) + TV(P_Y, P_{Y|0}) ≤ √(D₁/2) + √(D₀/2) ≤ √(D₁ + D₀) = √(2 I(W; Y)). ∎

**Typical-history rate.** Combine Lemma I″ with the chain rule, allowing a source-defined bad set:
* **Bad set.** Let B_j be a set of histories of length j−1, defined from ν alone.
* **Escape probability.** Let β_j be the largest probability, over all adaptive trees, that the transcript enters B_j.
* **Good-history rate.** Let ρ_j^good be the largest value of I(W; X_i | h) over histories h outside B_j.

Then I(W; Y) ≤ Σ_{j≤q} (ρ_j^good + β_j log 2).

**Forrelation application.** Let W select the forrelated Gaussian-sign law or the uniform law, each with probability 1/2. The one-query Forrelation algorithm accepts with probability (1+Φ)/2, so Δ = α_N/2 ≥ 1/π (Aaronson–Ambainis; the repo's Forrelation audit computes α_N). So I(W; Y) ≥ (1/π − 2√(2τ))²/2 = Ω(1) for small τ.

**Imported estimate (AA-bias).** Outside a bad set with Σ_{j≤q} β_j = o(1) for q = o(√N), a new coordinate's conditional law differs between the two hypotheses by bias O(√(j log N / N)). Consequently ρ_j^good = O(j log N / N).

Given AA-bias, Σ_{j≤q} ρ_j ≈ q² log N / N. Hence q = Ω(√(N / log N)), which matches κ_cert = O(√N) from rule L6 up to √log N.

**Status.** The reduction is complete. The AA-bias estimate is the conditional-bias ingredient of Aaronson–Ambainis's classical Ω(√N/log N) lower bound (arXiv:1411.5729). The repo's closed PR #948 also reports a lower bound of this order. The exact lemma statement in either source has **not** been checked here (no full-text access from this session). Forrelation is therefore calibrated two-sidedly up to √log N, **conditional on importing that estimate**.

### 8.3 Priority update for the framework paper (arXiv:2603.29256, MFCS 2026)

Abstract-level reading only; no host serving the full text resolves from this session. The paper characterizes, for **partial functions in the worst case over a promise set**, when deterministic and quantum query complexity are polynomially related. It uses promise-aware measures and *completion complexity* (the minimum of a measure over total completions). It also gives slice-dependent bounds on k-slice promise domains, and non-speedup criteria for low-influence functions and for "efficiently identifiable domains".

* **Relation to CI.** This is the closest prior art: a dichotomy-type characterization of speedups. It is worst-case and promise-based. CI is distributional (a source ν, average-case error), cost-valued rather than a polynomial-equivalence dichotomy, and targets arbitrary correlated sources. A source's support is a promise, but the source's weights carry additional structure. Simon and Forrelation hardness are distributional (information rate), not certificate-type.
* **Positioning.** CI is the distributional, cost-valued analogue of their promise characterization. "Efficiently identifiable domain" corresponds to rule R0, restriction until the posterior is resolved. Their slice-domain bounds are the worst-case analogue of Theorem SL.
* **Must still be checked against the full text:** whether they include any distributional variant.

## 9. Repository reconciliation (1 Dec 2026)

This section replaces my own rederivations with the repository's existing results, and maps every relevant completed result to a rule or lemma. Sources: a systematic pass over roughly 240 notes in `research/nightfall/`.

**Superseded by existing repository work.**

| Item in this note | Existing result to use instead |
|---|---|
| §2 Simon upper calibration (R1 representation after collision) | `ROUTE1_PAID_SIMON_INJECTION_20261122.md`: paid structure recovery, then injective labels via Zhandry's bound (rule L13). |
| §1 rule L3 (level-wise shadow) | `ROUTE1_SPECTRAL_RISK_SIMON` Theorem S1: source-defined, additive, sharp 1/2 constant, arbitrary reference Q. |
| Fixed-degree Simon being cheap (implicit in §5) | `SIMON_FIXED_DEGREE_AFFINE_ORBIT_TRANSFER_20261122.md`: Γ₁ = 0, Γ₂ = 1/(N−1)², Γ₃ exact, Γ₄ = Θ(1/N); Conjecture S (Γ_k ≤ C_k/N) is provisional. |
| "Recover-then-simulate" pattern (R0 → R1) | `PHASE_BLOCK_ROUTE1_COMPILER_20261122.md`, with exact C_W identities for decoded vs raw coordinates. |

**Upper-side results now included as rules:** L3 (spectral shadow), L9 (density-dominated mixtures), L10 (separators), L11 (spectral gap), L12 (product mixtures), L13 (injective labels), together with those already present: Route 1 (L1), #988 (L2), access coupling (L8), tensor fibers (L5) and the two-scale block theorem (L4).

**Further tools.**
* `ROUTE1_SHARED_WYNER_BUDGET_20261122.md`: many targets share one latent charge. This is a multi-target extension of κ_cert.
* `mixture_aa/fiber_uniform_rows/SWITCHING_FOOLING_20261119.md`: E|f(x) − f(x′)| ≤ 4d² max_j q_j for independent coordinate couplings (likely folklore). It is an alternative to the row bound inside L8.

**Lower-side results that bear on κ_info.**

| Result | Role |
|---|---|
| `wyner-worst-case-sharpness` (merged #1182, published flagship): a sparsified Forrelation family with optimal depth Θ(C_W) at degree 2 | κ_info must reach C_W on this family. Lemma I″ with W the Forrelation selector is the natural route; **new calibration row**. |
| `ROUTE1_CONVERSE_EXACT_FORRELATION` Thm A (Route 1 contrapositive) and Thm B (exact Forrelation information) | Lower-bound C_W and static resources, not Obs. They show static measures are large. They complement Lemma I″ but do not replace it. |
| `latent-mgf` (named Lean theorem `latent_exp_component_lower_bound`) | Mixture-size lower bound; a lower bound on rule L12's cost, not on Obs. |
| `SEPARATOR_Q2_STATE_READS` matching-order state-read lower bound | A family on which L10 is tight; a ready-made two-sided calibration. |
| `SIMON_MATCHING_FINNER_SHARP_RESOURCE_20261121.md` | Lower-bounds the static proxy κR(1 + ln M) for Simon. It confirms that static rules cannot calibrate Simon, which is why R0 and the transcript are essential (G2). |
| `2026-11-conditional-section-duality` | Nonadaptive vs adaptive separations. These are the input to a round-stratified version of CI. |
| `2026-11-change-local-authority/GREEDY_OBSTRUCTION.md` | Myopic information acquisition has unbounded gaps. A tightness proof for Lemma I's rate therefore cannot use greedy policies; it must use non-myopic R0 trees. |

**Novelty boundary after reconciliation.** In this note, the new items relative to the repository are:
* the two-measure formulation and Conjecture CI;
* the soundness composition across all rules;
* Lemma I / I″ with the typical-history chain rule;
* Lemma D;
* Theorem SL (slices via L8 plus the certified product simulator);
* the calibration ledger.

Everything else is existing NIGHTFALL work, now organized as rules.

## 10. CI on linear sources: repository status (PR history #946–#1296)

Setting: s is uniform in F₂^m, and the observed bits are ⟨g, s⟩ for rows g ∈ R. Restricted to these sources, CI is the "subspace-number dichotomy":

> classical cost of 𝒬_T ≍ poly(T, N_{poly(T)}(R)),

where N_r(R) is the largest dimension of a subspace contained in the set r·R of sums of at most r rows.

| Component | Result | Status |
|---|---|---|
| Lower side | #948 Thm C / #953: if V ⊆ r·R has dim k, an r-query algorithm (BV on V, then a bent predicate) forces ≈ k/2 classical parity queries | paper; subsumes manuscript Thm 5.4 |
| Upper side, frames | #948 Thms A, B: h-wise independence and (c, c′, h)-frames give poly(T, Λ_T) | paper; certificate = (P) → (T marginal) → product leaf |
| Balanced rows (covering radius ≤ poly(dual distance)) | #948 Thm F: all-or-nothing; CI holds | paper |
| Bounded doubling | #952 (merged): rank ≤ N₄ + 2K¹² + 8K²⁴ via PFR + Bogolyubov; CI holds | paper |
| Direct sums of circuits | #958: Λ_T ≤ 2 max(1, h(4T) − 1), independent of K | paper (archived) |
| **Frame form of Conjecture E** | **refuted**: grids (#954: N_r ≤ 2r, frame cost ≳ √L); tensor rows R(q, L) (#956–#958: N_r = O(r log m), yet Λ_T ≥ m^{1−η}) | paper; tensor subspace-evasiveness \|R ∩ W\| ≤ (dim W)^{log₂3} is Lean (#977) |
| Fiber upper side on the refuting family | tensor T = 1 (#960); T = 2 (tensor T2 series); every fixed T (#1229, #1257; *Nullity* v4.0 Lean: O(L^{2T−1})) | mixed: paper and Lean |
| Graph rows, T ≤ 2 | size-independent (*Beyond CI* paper); high-girth all-T (#1130) | paper |

**Reading.** The frame form of the dichotomy is false, but CI's form survives on every family tested.
* Tensor rows have N_r = O(r log m) = O(rL), and their true cost is poly(L) via the fiber leaf (L5).
* The refutation of Conjecture E is therefore evidence that the certificate calculus must contain a fiber leaf, which it does. It is not evidence against CI.
* (Correction to an earlier chat guess: tensor N_r is not L-independent, so CI does not predict L-independent tensor cost.)

**Sharpest open linear test.** Grid rows at T ≥ 3. They have N_r ≤ 2r and expensive frames (#954), and girth 4 falls outside the high-girth all-T theorem (#1130). Fiber bounds cover T ≤ 2 only. CI predicts poly(T) cost, independent of L.

**General-source lower-side assets.**
* #947: the low-degree Fourier test B_k(ν)² = Σ_{0<|S|≤k} (E_ν χ_S)². Advantage requires B_k to be non-negligible; this is the contrapositive of the spectral-shadow rule.
* #987 / #1137: a Route 1 converse (hardness forces C_W to be large), together with candidate Lean terminals for normalized circuits.
* #883 (Lean) and #946: the diagonal mixture has exponential product-mixture rank but C_W < 2 bits.

## 7. Next steps

1. **Rule L3 on slices** (§5 test). This is the cheapest external check.
2. **Typical-history version of Lemma I**, then the Forrelation lower calibration.
3. **Formalization:**
   * Lean definitions for κ_cert, extending `project/OUStatements.lean` with rules L0–L7; L2 threshold changed to max(2d, d+n).
   * Lean proof of Lemma I over finite types, which needs mutual information and Pinsker. Check Mathlib coverage first.
4. **Full-text reading** of arXiv:2603.29256, 2611.12795, 2610.06835 and 2609.35327 before any priority claim.
