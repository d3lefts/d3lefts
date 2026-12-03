# External case study: four-plus-two residual

**Ingested:** 2026-12-02  
**Classification:** External mathematical case study; not a NIGHTFALL theorem or original contribution.  
**Primary source:** [hodge.computer — four-plus-two residual](https://hodge.computer/#case/four-plus-two-residual/solution)  
**Upstream solution:** [hodge-computer/sextics — solution.md](https://github.com/hodge-computer/sextics/blob/main/data/four-plus-two-residual/solution.md)  
**Upstream PR:** [hodge-computer/sextics#282](https://github.com/hodge-computer/sextics/pull/282)

## 1. Exact target and status boundary

The protected existential target is **HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A**, with q = 1, A = X₀³Y₀³, and F = H_fpt(X₀,X₁,Y₀,Y₁) + B_fpt(X₂,Y₂).

The four-variable core is

    H_fpt = X₀⁶ + (5/7)X₀⁵X₁ + (5/7)X₀³X₁Y₀Y₁
            + (10/7)X₀X₁⁵ + (10/7)X₀X₁Y₀³Y₁
            + X₁⁶ + Y₀⁶ + (5/7)Y₀⁵Y₁ + (15/7)Y₀Y₁⁵ + Y₁⁶

and the binary summand is

    B_fpt = X₂⁶ + (15/7)X₂⁴Y₂² + (10/7)X₂²Y₂⁴ + Y₂⁶.

The core has the projective involution (X₀,X₁,Y₀,Y₁) ↦ (X₀,X₁,−Y₀,−Y₁). The solution reports that its boundary binary sextics are irreducible over Q with Galois group S₆, so the simpler quotient reduction used in another case is unavailable.

**Upstream evidence, carefully scoped.** PR #282 describes a complete Lean 4.36 existential solve, with theorem Submission.certificate, axioms [propext, Quot.sound, Classical.choice], zero sorry, zero banned tokens, 20 shared-library Lean modules, and 57 leanchecker --verbose replays. Its description reports that the full proposal check passed in 4h 21m 16s, with result lean-checked-awaiting-owner. NIGHTFALL has not independently checked out the upstream commit or replayed those jobs. On reconciliation, the upstream GitHub PR metadata confirms merge at 2026-12-02T00:24:50Z, head `b15a589a14c24debf843eb8e6e4b7cc0fb7a95cd`, merge commit [`c06383ff72df958f427adf51597c4dd57e9a3f17`](https://github.com/hodge-computer/sextics/commit/c06383ff72df958f427adf51597c4dd57e9a3f17). This confirms repository integration, not an independent NIGHTFALL replay.

The proof is existential. The solution explicitly says no expanded witness.json is exported and no concrete polynomial tuple (D,N,Q) is materialized. It proves existence of a certificate, not an explicit rational primitive available for downstream computation.

## 2. Proof architecture: two logically distinct engines

The proof works over the 44-parameter universal involution-even degree-six family H_t in four variables, over K = Frac(C[t₀,…,t₄₃]). It identifies a 48-dimensional symbol frame B₆ ⊕ B₁₂, of dimensions 32 + 16, and a generic rational-realization kernel inside it.

### A. Nonemptiness: norm-contact geometry and algebraic de Rham cohomology

A 45-parameter polynomial map

    Ψ_cyc : A⁴⁵ → A⁴⁴
    (Q₁,Q₂,g₂,A,B) ↦ Q₁³ + Q₂g₂ + A² − B²

has an explicit integral seed with full differential rank 44 and smoothness/regularity certificates. Its generic fiber supplies a smooth projective genus-four norm-contact curve on the cyclic threefold u³ + H_t = 0.

The proof constructs a nonzero regular one-form on that curve, an explicit Gysin class, and a nonzero cup/residue pairing. The resulting bi-eigenclass vanishes on a specified off-graph affine open. Künneth decomposition and linear-functional extraction produce a nonzero vector in the generic symbol kernel.

This is not a numerical existence argument: the source describes exact integer seed certificates, a Dedekind-curve construction, Scheja–Storch trace regularity, explicit cocycles, and algebraic residue identities.

### B. Rigidity: complementary-prime p-curvature

The generic kernel is stable under the Gauss–Manin connection. A Fermat specialization and differential-minor stability preserve its rank. The proof then specializes at complementary primes:

- Split primes p ≡ 1 (mod 6): the 36 tangent directions act strictly forward from B₆ to B₁₂.
- Inert primes q ≡ 5 (mod 6): the same directions act strictly backward.

An exact (32,16) incidence/fiber-combinatorics argument forces the specialized stable subspaces to be simultaneously zero or full. Therefore the characteristic-zero generic kernel is either zero or the entire 48-dimensional frame. Since part A proves nonemptiness, it is full and contains the target symbol X₀³Y₀³.

The solution explicitly credits fqlx for the two-prime p-curvature simplicity strategy. Preserve that attribution.

### C. Generic-to-target specialization and suspension

A generic rational primitive is cleared of spatial and parameter denominators to obtain a polynomial PDE over the parameter ring. The chosen denominator may vanish identically at the target parameter. The proof handles this rather than assuming it away:

1. Choose a parameter line t(s) = t₀ + s(t₁ − t₀) to a point where the cleared denominator is not identically zero.
2. Factor its vanishing order sᵐ at s = 0.
3. Use the twisted parameter connection ∇ₛ(f) = ∂ₛf − (5/3)(∂ₛHₛ/Hₛ)f, which commutes with twisted divergence and preserves regularity at s = 0.
4. Apply ∇ₛᵐ, evaluate at zero, and divide by m! to recover a solution at the exact target.
5. Homogenize algebraically and apply the cited §2.8 cyclic suspension to obtain the six-variable certificate.

This is an unconditional pole-removal specialization argument, not a generic-open-set assertion.

## 3. Reusable algebraic de Rham library

The upstream PR describes a sextic-independent 20-module library under formal/lean/HodgeComputer/Constructions/CechDeRham/. Its stated components include:

- Finite-cover alternating Čech–de Rham complexes for separated schemes, functorial pullbacks, cup products, supported cohomology, Zariski excision and Mayer–Vietoris.
- Local de Rham purity from permutable regular sequences, plus product purity.
- Scheme-level algebraic de Rham Künneth, cup-product pushforward/projection formula, eigenspace collapse and dual-functional extraction.

The case solution identifies exists_ker_ne_zero_of_tensor_vanish as a way to extract a nonzero kernel vector without invoking Poincaré duality. The PR description reports all 20 library modules compiled with zero compiler warnings. These are upstream-reported facts pending NIGHTFALL reproduction.

## 4. Transfer candidates — hypotheses before analogy

These are method-level connections only. None is a theorem transfer to Wyner common information, Körner common information, NIGHTFALL product-space results, or the observability program.

| Mechanism | What must be reconstructed before transfer |
|---|---|
| Complementary-prime rigidity | An integral model; a connection-stable submodule; compatible good reductions at two complementary prime classes; exact rank preservation; and explicit opposing strict-growth operators on a finite incidence structure. |
| Twisted-connection specialization | A parameterized operator identity; a cleared polynomial equation; a controlled finite denominator-vanishing order; a connection commuting with the operator and preserving the local regular subring; and a nonzero factorial in the base field. |
| Čech–de Rham / purity / Künneth | A suitable separated scheme and finite affine cover; the required characteristic and regular-sequence hypotheses; explicit supported-cohomology maps; and a checked Künneth/pushforward construction. |
| Norm-contact / Gysin nonemptiness | A parameter map with a certified full-rank seed; smoothness and regularity certificates; a global class with a nonzero computable pairing; and an exact route from that pairing to the target kernel. |

**No direct Wyner/Körner claim.** The shared phrase “two-prime” does not identify either common-information functional. A possible NIGHTFALL research question is whether some finite-dimensional information operator admits two independently verifiable actions that force a zero/full invariant-subspace dichotomy. That is only a hypothesis. It needs a precise representation, candidate operators, a finite test, and a counterexample search before it belongs in a theorem statement.

## 5. Reproduction and adversarial audit plan

1. Freeze the upstream PR head/merge commit and exact repository tree; hash solution.md, the 20 library modules, Solution.lean, compiler lock, and verifier scripts.
2. Re-run the upstream protected verifier at the exact pinned Lean 4.36 environment; independently replay the named terminal theorem and audit the exact axiom list.
3. Independently reconstruct the 48-dimensional frame, all 36 forward/backward edge actions, the four-entry rank profile, and the two-prime dichotomy using exact finite-field arithmetic.
4. Attack the generic-to-target lift at denominator order m = 0, m > 0, target denominator identically zero, and parameter-line degeneracies; check commutation and regular-at-zero lemmas independently.
5. Audit the norm-contact seed, Jacobian rank, smoothness, Artinian regularity, trace/residue identities, support-purity hypotheses, and Künneth extraction. Seek the smallest counterexample to each claimed local lemma.
6. Compare each construction with the cited classical ingredients and the source's own Chapter 3B/3D framework. Novelty belongs to the exact formalized construction and its scope only after dated prior-art review.

**Budget / stop rule:** First inspect the immutable upstream receipt and replay only the named dependency closure. Do not install a local Lean toolchain in the NIGHTFALL sandbox; repository instructions require the pinned GitHub Actions runner. Stop if source identity, compiler pin, or protected target cannot be recovered. No NIGHTFALL Lean port is authorized by this ingestion.

## 6. Provenance and attribution

- Case and solution are in the hodge-computer/sextics project; PR #282 is titled “Solve four-plus-two-residual (q = 1) with algebraic Čech–de Rham & Künneth library”.
- The PR description identifies benediamond as the proposal author and credits fqlx for the two-prime p-curvature simplicity strategy.
- The PR describes the work as prepared with AI assistance under contributor supervision.
- Upstream sources: [full solution](https://github.com/hodge-computer/sextics/blob/main/data/four-plus-two-residual/solution.md), [PR #282](https://github.com/hodge-computer/sextics/pull/282), [technical guide](https://github.com/hodge-computer/sextics/blob/main/docs/03b-weighted-threefolds.md).
- NIGHTFALL ingestion status: **recorded, not independently replayed; no novelty or theorem-transfer claim.**

## 7. Next decisive experiment

The cheapest useful experiment is not a NIGHTFALL formalization. First recover the exact upstream PR head and run its existing immutable receipt verifier. If that succeeds, independently implement a small exact finite-field checker for the split/inert 32+16 edge-action dichotomy and compare its rank profiles with the Lean definitions. This isolates the most reusable and least geometrically entangled mechanism before attempting any cross-domain transfer.
