# Observation complexity under correlated sources: a unifying statement

**NIGHTFALL research note, draft v0.1, 1 December 2026.** Research owner: Devin J. Wright. Drafted with Claude from the abstracts of the 13 NIGHTFALL Zenodo records and the repository's certified Wyner simulation (`route1_wyner_general`).

**Status:** statement draft for author review. Theorems A, B and Propositions R, S below have short written proofs that have not been independently reviewed. Conjecture U is open. Nothing here is Lean-certified. The Lean file `project/OUStatements.lean` contains only definitions and `Prop`s (no proofs, no `sorry`). It is **not frozen** until the author signs off. No novelty is claimed for Theorem A, which is an elementary k-wise-independence-style fooling argument.

## Prior-art reconciliation (added 1 Dec 2026, after the first draft)

The first draft was written before a systematic repository search. That search shows that most of §2 is already NIGHTFALL work:

* **Theorem A is PR #988** (merged 22 Nov), `structural_information/LOW_DEGREE_QUERY_RISK_CONSERVATION_20261121.md`, Theorem 1. It uses the **sharper threshold k = max(2d, d+q)**, not 2d + n: since t² = Σ c_ℓ² 1_ℓ, t² needs order q only. It also proves the converse and the necessity of 2d. The finite core is kernel-checked: `LocalMomentRisk.exact_squared_risk_transfer` and `LocalMomentAtoms.exact_squared_risk_of_atom_marginals`, runs 45056943338 and 45057135352. The Lean layer should adapt these, not re-prove A. The thresholds in `OUStatements.lean` should change to `max (2*d) (d+n)`; that edit is pending author sign-off.
* **Theorem B is PR #988 Theorem 3**: Route 1 transfer to any moment-matched law. The ν′ = uniform special case is `DUAL_DISTANCE_GRAPH_PHASE_RISK_SIMULATION_20261122.md`. The only new item here is naming the infimum C_W^{(k)}.
* **The approximate versions already exist and constrain the calculus.** `UPSTREAM_DIMENSION_CONTROLLED_TRANSFER_20261122.md` shows that approximately matching marginals fail to transfer risk already at degree 2. The right additive certificate there is level-wise (Theorem 3), plus a χ² multiplicative form (Theorem 4). `ROUTE1_ACCESS_COUPLING_20261122.md` adds coupling-based transfer. The certificate calculus in §3 uses exact shadows only, so it omits these mechanisms.
* **Conjecture U is a formalization of an existing open flagship question:** PR #987 / `TASK_AWARE_TRANSCRIPT_REPRESENTATIONS_20261121.md` ("source-defined, transcript-adaptive representation quantity"). U must pass that note's gates. Noncircularity: met, since certificates are target-blind. Calibration: **Simon at O(√N)**, duplicated bits, even parity, and Forrelation. Simon is a likely counterexample to the exact-shadow calculus, because Simon's marginals are only approximately uniform; see Conjecture S in the upstream note. **T4 (Simon) is therefore added as the first test.**
* **External prior art: not yet checked.** Search snippets point to papers that must be read before any novelty statement: arXiv:2603.29256 (a framework for ruling out quantum speedups, reportedly characterizing superpolynomial speedup via domain-identification complexity vs approximate degree), 2610.06835 (distributional quantum query complexity), 2609.35327 (distributional AA variants), 2608.19158 and 2608.20297 (speedups require structure), and the k-wise/PRG literature on fooling trees with low-degree leaves (e.g. arXiv:1801.03590, Lemma 7.6). The fetch tool could not reach arxiv.org from this session.

## 0. Why this statement

Papers I, II, V, VI, the coset-mixture paper and the nullity-projection paper each bound the same quantity (the number of coordinate queries needed to estimate a bounded low-degree target under a correlated source), but each uses a different measure of the source: Wyner common information C_W, fiber multiplicity, rank density, latent representation cost. The goal is one measure, κ, with matching upper and lower bounds:

> Obs_d(ν, τ) = poly(d, 1/τ) · Θ(1 + κ_d(ν)).

Two existing results shape what κ can be:

* **C_W alone is too large.** Tensor-character sources have exponential C_W but polynomial query cost (*Beyond Common Information*; *Nullity Spectral Projection*). Duplicated independent bits have C_W linear in n and query cost poly(d/τ) (*Dimension-Free*, §latent).
* **A static latent representation alone is too large.** For the depth-L tensor code, every exact query-local representation satisfies b·r·(1 + C_W(μ)) ≥ (4/3)^L (`2026-11-24-claude-tensor-wyner-synthesis/PROOF.md`). This rules out the "latent representation" κ proposed in the earlier chat summary.

The statement below therefore makes κ a **certificate cost**. It combines four source-only mechanisms, each of which is individually sound, and conjectures that they are jointly complete. Aaronson–Ambainis is now a theorem (Turturean, arXiv:2611.09773), so it enters as the product base case rather than as a hypothesis.

## 1. Model

* Coordinates ι, alphabet α (both finite). A source is any probability mass function ν on α^ι. Correlations are arbitrary.
* A **target** is a function f : α^ι → [0,1] of **interaction degree** ≤ d: f = Σ_S g_S, where g_S reads only the coordinates in S and |S| ≤ d. A T-query quantum acceptance probability has interaction degree ≤ 2T.
* A **tree** is a deterministic adaptive decision tree over coordinate queries with real leaves. Its error is mse_ν(f, t) = E_ν(f − t)².
* **Budget n suffices** (`BudgetSuffices ν d τ n`): every target of degree ≤ d has a tree of worst-case depth ≤ n with mse ≤ τ. The tree may depend on f.
* **Observation complexity** Obs_d(ν, τ) is the least sufficient budget. It is at most |ι|.

The mean-square and (ε, δ) formulations are equivalent up to polynomial factors for [0,1]-valued targets: mse ≤ ε² + Pr[|f − t| > ε] after clipping, and Pr[|f − t| > ε] ≤ mse/ε².

**Marginals.** ν ≡_k ν′ means E_ν g = E_ν′ g for every g that reads at most k coordinates.

**Shadow common information.** C_W^{(k)}(ν) = inf { C_W(ν′) : ν′ ≡_k ν }. It satisfies C_W^{(k)} ≤ C_W, and it is nondecreasing in k.

**Query-local representation (b, r)** (exact form, as in the Wyner paper): a latent law μ on β^Λ and a map Φ with Φ_*μ = ν. Each observed coordinate reads at most b latent coordinates, and each latent coordinate is recovered on supp μ by an observed-query tree of depth ≤ r.

## 2. Results with written proofs (proof obligations for Lean)

**Theorem A (marginal locality).** If ν ≡_{2d+n} ν′, then mse_ν(f, t) = mse_ν′(f, t) for every target f of degree ≤ d and every tree t of depth ≤ n.

*Proof.* Let ℓ range over the leaves of t, with values v_ℓ. The indicator 1_ℓ(x) of reaching ℓ reads only the ≤ n coordinates queried on that path. Pointwise, (f − t)² = Σ_ℓ 1_ℓ (f − v_ℓ)². Expanding f = Σ_S g_S gives 1_ℓ(f − v_ℓ)² = Σ_{S,S′} 1_ℓ g_S g_S′ − 2v_ℓ Σ_S 1_ℓ g_S + v_ℓ² 1_ℓ. Every term reads at most 2d + n coordinates. Linearity finishes the proof. ∎

**Corollary A′.** Whether budget n suffices for ν depends only on ν's marginals of order ≤ 2d + n.

For example, the parity-tilted laws of `2026-11-correlation-stable-aa/PARITY_CAMOUFLAGE_20261113.md` agree with the uniform law on all marginals of order < |ι|. They therefore have exactly the uniform law's budgets whenever 2d + n < |ι|, even though their heat-bath influences vanish.

**Imported input (Wyner, mean-square form).** There is a polynomial A(d, τ) such that A(d, τ)(1 + C_W(ν)) < n implies that budget n suffices for ν. This comes from the certified `route1_wyner_general` (worst-case depth, probability form) by the conversion in §1. Writing out that conversion in Lean is an adapter obligation.

**Theorem B (shadow–Wyner).** If ν′ ≡_{2d+n} ν and A(d, τ)(1 + C_W(ν′)) < n, then budget n suffices for ν. In particular Obs_d(ν, τ) ≤ min { n : A(d, τ)(1 + C_W^{(2d+n)}(ν)) < n }.

*Proof.* Apply Wyner to ν′, then Corollary A′. ∎

**Proposition R (representation transfer).** If ν has a (b, r) representation with latent law μ, and budget n suffices for μ at degree b·d, then budget r·n suffices for ν at degree d.

*Proof.* f∘Φ has degree ≤ b·d, because g_S∘Φ reads ≤ b|S| latent coordinates, and it is [0,1]-valued. Replace each latent query in the latent tree by its depth-r recovery tree. The trees agree on Φ(supp μ). Recovery makes Φ injective on supp μ, so mse_ν = mse_μ. ∎

**Proposition S (restriction).** Suppose that for some coordinate j and tolerances τ_a ≥ 0 with Σ_a ν(x_j = a) τ_a ≤ τ, budget n suffices for every conditional law ν(· | x_j = a) of positive mass at tolerance τ_a. Then budget n + 1 suffices for ν.

*Proof.* Query x_j and use the branch tree. The mse is the mass-weighted average of the branch errors. ∎

## 3. Certificate calculus and Conjecture U

A **certificate** (Lean: `Cert A ν d τ n`) is built from two rules that never look at the target:

1. **Shadow–Wyner leaf:** some ν′ ≡_{2d+n} ν with A(d, τ)(1 + C_W(ν′)) < n.
2. **Restriction:** query a coordinate and certify each branch with weighted tolerances (Proposition S).

A **certified budget** N (`CertBudget`) is one representation (b, r) followed by a certificate for the latent law at degree b·d, with r·n ≤ N. The identity representation is always available.

**Soundness (`CertSound`).** A certified budget is a sufficient budget. This follows by induction from Theorem B, Proposition S and Proposition R.

**Conjecture U (unification).** There are a polynomial Wyner budget A and an exponent c such that, for every source ν, degree d ≥ 1 and τ ∈ (0, 1], with P = c(d/τ)^c:

> CertBudget(ν, d, τ) ≤ ⌈P⌉ · (1 + Obs_d(ν, τ/(P+1))).

Together with soundness, this would make the source-only certificate cost and Obs equal up to polynomial factors in d/τ. That would be the single measure κ sought in §0.

**Why it is not a tautology.** Obs lets the tree depend on the target f. A certificate is chosen from the source alone. The conjecture says that knowing the target never saves more than a polynomial factor over the best target-blind combination of marginal shadows, restrictions, a representation, and common information.

**How it can fail.** Soundness gives certified cost ≥ Obs. So hard sources (large Obs) can never refute U. A counterexample must be an **easy source with no cheap certificate**. This dictates the falsification tests in §5.

## 4. Calibration against existing NIGHTFALL results

| Known result | Mechanism in the calculus | Status |
|---|---|---|
| Product laws, AA / Turturean (`ProductSimulation`) | shadow–Wyner with ν′ = ν, C_W = 0 | fits |
| *Dimension-Free* Wyner theorem | shadow–Wyner with ν′ = ν | fits (imported) |
| Wyner lower bound: linear C_W is worst-case necessary | Obs large ⇒ no tension | consistent |
| Duplicated independent bits | representation b = r = 1 onto a product latent | fits. Wyner alone and shadow alone both fail (Note 1). |
| Parity-tilted laws | shadow ν′ = uniform | fits for 2d + n < \|ι\| |
| Coset mixtures, rank-paid (*Localized Structural Information*) | restriction on the deletion set S_L, then ? | **open (T2)** |
| Tensor characters, Obs = poly(L) (*Beyond CI*, *Nullity Spectral Projection*) | representation alone fails ((4/3)^L bound); shadow + restriction unknown | **open (T1)** |
| Bounded-degree graph sources, two queries (*Beyond CI*) | unknown | **open (T3)** |
| Phase retrieval, adaptive vs continuous (Papers III, IV) | different oracle model | out of scope |

**Note 1 (shadow alone fails for duplicated bits).** Let ν be n independent uniform bits, each copied twice. Any ν′ ≡_k ν with k ≥ 2 forces each pair to be equal almost surely. Conditional independence given W then makes each bit a function of W, so C_W(ν′) = H(ν′) ≥ min(k, n) log 2, taking one coordinate from each of min(k, n) distinct pairs. With k = 2d + n ≥ n, the shadow–Wyner condition A(1 + n log 2) < n is infeasible once A log 2 ≥ 1. The representation rule is therefore genuinely needed.

## 5. Decisive tests (each is either a theorem for U or a counterexample)

* **T1. Tensor characters at depth L.** Is there a certified budget poly(L) at fixed d and τ? A natural route is restriction to a small set of queries that splits the code into blocks, plus a shadow at order 2d + n that is a low-C_W mixture. If no certificate exists, U is false as stated, and the fiber-multiplicity mechanism must be added as a fifth rule. That outcome would also be informative.
* **T2. Coset mixtures with residual dual rank density ≤ 1/L.** After restricting on S_L, does the residual law admit a shadow with C_W = O(1)? The rank-paid analysis suggests yes, via low-order marginals of a low-density dual being nearly product.
* **T3. Bounded-degree graph sources.** These test the same question at two queries.

Exact finite experiments for small L (computing Obs and the best certificate by search) are a cheap first falsification step for T1.

## 6. What a proof of U would give

* One theorem with Papers I, II, V, VI and the coset and nullity results as special cases, or as explicit certificate constructions.
* A criterion for quantum query advantage on structured inputs, in the variant **U_Q** where targets are restricted to T-query acceptance probabilities. For that variant, the representation-and-shadow lower bounds must still hold within the smaller class. The *Dimension-Free* lower bound already holds "even for constant-query quantum acceptance functions", which is encouraging but not sufficient.

## 7. Lean layer (`project/`)

`OUStatements.lean` (Mathlib only, self-contained) defines `QTree`, `IsLaw`, `InteractionDegreeLE`, `mse`, `BudgetSuffices`, `obs`, `MarginalsAgree`, `wynerCI`, `shadowCI`, `QueryLocalRep`, `mass`, `cond`, `Cert` and `CertBudget`. It states:

| Lean `Prop` | Section |
|---|---|
| `ObsWellDefined` | §1 |
| `MarginalLocality` | Theorem A |
| `BudgetMarginalInvariance` | Corollary A′ |
| `WynerMSEBound` | imported input |
| `ShadowWynerBound`, `ShadowWynerFromParts` | Theorem B |
| `RepresentationTransfer` | Proposition R |
| `RestrictionRule` | Proposition S |
| `CertSound` | soundness |
| `UnificationConjecture` | Conjecture U |

**Adapter obligations** (listed in the file header) connect these definitions to the certified `HasProdDegreeLE`, `Route1Polylog.wynerCI` and `DTree`.

**v0 limitation.** `CertBudget` allows one representation at the top only. A richer closure, with representations inside restriction branches, is a v1 question. Allowing it only weakens the conjecture, never invalidates soundness.

**Replay unit:** `.nightfall/units/ou-statements-draft.json`, for diagnostics only. It is not a certification target until the statements are frozen and proofs exist.

## 8. Suggested next steps

1. Author review of definitions, especially worst-case vs expected depth, and the tolerance slack in U. Then freeze `OUStatements.lean` and record its SHA-256.
2. Prove Theorem A, Propositions R and S, and soundness in Lean. All are elementary.
3. Write the `WynerMSEBound` adapter from `route1_wyner_general`.
4. Run the T1 small-L exact experiment.
