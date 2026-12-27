# NIGHTFALL — Pure Informational Complementarity: Research Contract v0.3

Date: 2026-11-13. Status: two prior finite-model exact theorems; new analytic extensions and exact-rational audits; not independent theorem review, not Lean certification, not a world-first claim.

## Objective

Make **pure informational complementarity** the signature mechanism for coupled human/AI systems engineering: authorized mission context and authenticated configuration/change scope, individually uninformative about a task-relevant target, jointly identify which physical distinction to measure. Quantify **total cost of justified action**: priced context acquisition, trusted physical sensing, computation, verification, human review, and invalidation under change. Aim for matched source-preserving lower/upper bounds under realistic noise, graph dependencies, and versioned updates.

## Baseline evidence (prior finite model)

1. **Mission–change row/column separation:** For r×r Boolean components, a mission row and authenticated change column define a single current-version critical coordinate. The exact zero-error safe-path sensing cost is r² (neither), r (either), 1 (both). The proof assumes independently realizable one-site failure worlds, reliable unchanged-component certificates, and no later sensor reads after missing context is revealed.
2. **Pure complementarity routing:** Independent uniform T,A in Z_r and K=T+A (mod r) give I(K;T)=I(K;A)=0, I(K;T,A)=log2(r). The exact pre-revelation zero-error read costs are r:r:r:1. No claim that modular addition or XOR is new.

### Exact separation between *joint cost reductions* and *pure complementarity*

Let C(S) be required safe-path reads when context sources in S are known, and V(S)=C(empty)-C(S) be the sensing saving. The discrete interaction V({T,A})-V({T})-V({A}) is **-(r-1)² for the row/column construction** and **+(r-1) for the modular routing construction**. Thus the first is a useful intersection/assurance control but exhibits diminishing-return savings; only the second exhibits strict positive *operational* complementarity with zero individual Shannon information. Do not describe both as pure synergy.

Earlier Python finite audits: 25 row/column cases, 131 routed cases; counterexample to forged manifest. Earlier checker checksum as reported in v0.2: `a45e9923e103dbe1179b353707c9115fd6058f41b159751d3c3e10ad94ecc85a`. These were finite audits, **not Lean proof receipts**.

## New analytic proposition N1 — Exact noisy metadata mechanism

Assume T,A are independent uniform Z_r. Let (U,V) be any jointly distributed Z_r² noise, independent of (T,A). Let Y_T=T+U, Y_A=A+V, K=T+A, W=U+V (all modulo r). Then:

- I(K;Y_T)=I(K;Y_A)=0.
- The posterior P(K=k|Y_T=x,Y_A=y) = P(W=x+y-k).
- Therefore H(K|Y_T,Y_A)=H(W) and I(K;Y_T,Y_A)=log2(r)-H(W).

*Proof.* Conditioned on any fixed (U,V), the pair (Y_T,Y_A) is uniform on Z_r², so it is independent of (U,V) and W. The identity K=Y_T+Y_A-W implies the posterior. Single-source independence follows because the unrevealed other original source is uniform. QED.

**Consequences.** Individual metadata noise does not determine value of joint routing: if V=-U mod r, W=0 and routing is exact even if the two metadata channels are individually noisy. If W has full support, every target remains possible after observing both metadata sources, so a zero-error safe-path deterministic exact-read verifier must inspect all r candidates, despite H(W) being arbitrarily small. Under deterministic posterior-risk tolerance δ for the one-fault-at-K model and an always-accept all-safe requirement, the smallest read panel has size n_δ=min{|S|:P(K∈S|Y)≥1-δ}, equal to the number of largest W atoms needed to cover probability 1-δ. This is a **Bayesian risk contract**, not worst-case soundness. Randomized panels change the optimum to a fractional cover and are not covered by this cardinality claim.

**Structural warning.** For any K,T,A, I(K;T,A)=I(K;T)+I(K;A)+I(T;A|K)-I(T;A). Thus zero individual information and conditional independence of T and A given K imply zero joint information. Pure synergy demands excess conditional dependence (or a conditionally coupled generative mechanism); a naïve conditionally independent observation model cannot represent it.

## New analytic proposition N2 — Dependency-cone zero-error theorem

Finite directed graph G on n components, edges u→v representing possible invalidation of v's prior certificate by a change to u. A correctly authenticated change set Δ has potential invalidation closure C_G(Δ) (forward reachability). An authorized mission requires a set M of components. When evidence available before sensing restricts (M,G,Δ) to a finite feasible family F(m), let R(m)=union over F(m) of (M ∩ C_G(Δ)). If (i) all nodes not in R are certified safe and valid for the current version; (ii) each i in R admits a permissible one-fault unsafe world observationally identical to the all-safe world unless i is read; (iii) a query exactly returns one named component's current-version state; (iv) no post-revelation reads are allowed, then the exact minimum zero-error reads along the all-safe path is |R(m)|.

*Proof.* Every i in R must be read to separate the all-safe world from its allowed single-fault world; reading all R suffices under the unchanged/certificate contracts. QED. This extends the set-union indistinguishability proof to dependent directed systems. The independent-fault realizability assumption is essential: graph reachability alone is NOT a universal lower bound on real physical systems.

## New analytic proposition N3 — Version-churn feasibility transition

Suppose every version offers at most L distinct current-version exact component reads before an arbitrary authenticated change invalidates all prior readings, and acceptance must concern a single current snapshot. For an all-safe accepting zero-error verifier under N2 assumptions, certification in an epoch is impossible if L<|R(m)|; reading R(m) succeeds if L≥|R(m)| and the version remains stable during those reads. Thus if 1≤L<r, the pure routing construction with both signed context values is feasible while either input alone is not. This is an exact *availability/feasibility separation*, not merely a read-cost ratio. Excludes stale-read carryover unless specifically certified.

## Controlled noisy sensor extension / imported sequential statistics

For finite one-fault alternatives H_i versus H_0, a trusted action q with cost c_q>0 returns a finite vector with **arbitrary correlations within the vector**. Conditional on the true fixed hypothesis and the adaptively selected action, rounds have the specified fresh observation kernel P_h^q. Assume all relevant ordered KL divergences are finite and identifiability holds, with bounded log likelihood ratios. Let d_i(q)=D(P_0^q||P_i^q). Define κ(R)=min_{x_q≥0}∑c_q x_q subject to ∑d_i(q)x_q≥1 for every i∈R. A stopped-transcript KL argument gives safe-world expected cost at least [kl(1-δ,δ)]κ(R). Under the stated finite fresh-noise assumptions, periodic designs plus sequential likelihood-ratio stopping attain κ(R)log(1/δ)+o(log(1/δ)) as δ→0 for testing safe versus any one-fault alternative with uniformly bounded two-sided errors.

This is a special formulation of **existing controlled-sensing/sequential-testing results** (Chernoff, Nitinawarat–Atia–Veeravalli), **not** a claim of original sequential statistics. It does not establish optimality with persistent latent/common-cause noise across rounds, nonstationary unversioned observation kernels, unidentified physical failure models, or adversarially false change manifests. In particular, repeated readings Y_t=X⊕B with a persistent unobserved flip B of probability p cannot make error vanish below p, despite each reading having a BSC(p) marginal.

### Conjectural/unproven frontier

A *source-matched, certificate-bearing, compositional separator theorem* for systems with graph-coupled fault propagation, correlated sensing across time, authenticated asynchronous version changes, and bounded human review. Desired leading term depends on a task-and-change **information interface separator** rather than entire system size, with matched lower bound, explicit revalidation cost, and a compact independently checkable certificate. It must strictly improve on merely repackaging PID/XOR, stopped-KL controlled sensing, standard graph invalidation, or assumption-guarantee assurance case change analysis.

## Evidence, audit, and controls

Local exact checker `check_complementarity_v03.py` uses Python Fraction. It independently constructs noisy posterior tables (full latent-state enumeration and modular-noise aggregation), checks exact sourcewise independence, enumerates deterministic posterior sensor panels, and independently tests graph reachability against brute-force minimal panels. Results: 18 noisy instances, 174 noisy contexts, 4,096 graph instances, 65,536 panels. See `checker_results_v03.json`. No physical experiment or formal Lean compiler performed for N1–N3. An independent implementation and source-level Lean proofs are next gates.

**External references checked this session:** Williams & Beer/PID lineage (e.g. Kolchinsky 2022); Nitinawarat, Atia, Veeravalli 2013 controlled sensing; Nitinawarat & Veeravalli 2015 controlled Markovian sensing; Golovin & Krause adaptive submodularity; Zhang & Xu, arXiv:2609.28520 (Sep 2026) task-conditioned active observability; ACCESS (2024) dynamic assurance cases and change impact; Digital Twin Consortium (Aug 2026) four-layer framework. These works already cover much of the individual machinery.

## Cheapest decisive next experiments, in priority order

1. **Misleading common cause:** compare anti-correlated, independent, and persistent noise with matched individual marginals and equal sensor cost. Predict cancellation preserves routing, iid metadata error destroys zero-error savings, persistent sensor error prevents δ→0. Check posteriors against exhaustive exact enumeration and empirical simulated traces.
2. **Asynchronous version skew:** produce paired traces with same apparent metadata and sensor reads but different true current target. Determine minimal attested version-binding bits or validity windows; independent state-machine model checker attacks stale evidence use.
3. **Interconnected modular benchmark:** generate small adversarial directed graphs; vary mission set M, change scope Δ and stable read window L; certify exact minimal panels by exhaustive search and compare the cost of graph-closure computation and certificate authentication.
4. **General controlled sensing:** allow vector-valued correlated group queries and priced costs; independently solve exact rational LP in bounded examples and compare to exhaustive sequential policies, preserving the same source kernels.
5. **New invariant or stop:** only promote to a landmark contribution if a proven and independently checked separator invariant gives a substantial asymptotic or feasibility gain not subsumed by prior art.

## Discovery graph

Mission/config source → joint routing algebra → posterior net-noise invariant → exact safe-path sensing panel → versioned dependency closure → noisy information-cover LP → verifier receipts → failure cases (forgery, staleness, persistent noise) → compositional separator conjecture.

Credit prior work and seek independent adversarial review. Do not publish or submit externally without human authorization.
