# External case study: four-plus-two residual

**Ingested:** 2026-12-02  
**Classification:** External mathematical case study; not a NIGHTFALL theorem or original contribution.  
**Primary source:** [hodge.computer — four-plus-two residual](https://hodge.computer/#case/four-plus-two-residual/solution)  
**Upstream solution:** [hodge-computer/sextics — solution.md](https://github.com/hodge-computer/sextics/blob/main/data/four-plus-two-residual/solution.md)  
**Upstream PR:** [hodge-computer/sextics#282](https://github.com/hodge-computer/sextics/pull/282)

## 1. Exact target and status boundary

The instance is the protected existential certificate problem
`HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A`
for
[
q=1,qquad A=X_0^3Y_0^3,qquad
F=H_{m fpt}(X_0,X_1,Y_0,Y_1)+B_{m fpt}(X_2,Y_2),
]
where
[
egin{aligned}
H_{m fpt}={}&X_0^6+\frac57X_0^5X_1+\frac57X_0^3X_1Y_0Y_1
+\frac{10}7X_0X_1^5+\frac{10}7X_0X_1Y_0^3Y_1\
&+X_1^6+Y_0^6+\frac57Y_0^5Y_1+\frac{15}7Y_0Y_1^5+Y_1^6,\
B_{m fpt}={}&X_2^6+\frac{15}7X_2^4Y_2^2+\frac{10}7X_2^2Y_2^4+Y_2^6.
end{aligned}
]
The four-variable core has the projective involution
(sigma(X_0,X_1,Y_0,Y_1)=(X_0,X_1,-Y_0,-Y_1)). Its boundary binary sextics are reported in the solution as irreducible over (mathbb Q) with Galois group (S_6), ruling out the simpler quotient reduction used in a different case.

**Upstream evidence, carefully scoped.** PR #282 describes a complete Lean 4.36 existential solve, with `Submission.certificate`, axioms `[propext, Quot.sound, Classical.choice]`, zero `sorry`, zero banned tokens, 20 shared-library Lean modules, and 57 `leanchecker --verbose` replays. Its PR description reports that the full proposal check passed in 4h 21m 16s, with result `lean-checked-awaiting-owner`. NIGHTFALL has not independently checked out the upstream commit or replayed those jobs. The PR search record available at ingestion did not establish its current merge/owner-acceptance state; do not silently upgrade that status.

The proof is existential. The solution explicitly says no expanded `witness.json` is exported and no concrete polynomial tuple ((D,N,Q)) is materialized. The theorem proves existence of a certificate, not an explicit rational primitive available for downstream computation.

## 2. Proof architecture: two logically distinct engines

The proof works over the 44-parameter universal (sigma)-even degree-six family (H_t) in four variables, over
(K=operatorname{Frac}(mathbb C[t_0,ldots,t_{43}])). It identifies a 48-dimensional symbol frame (B_6oplus B_{12}), of dimensions (32+16), and a generic rational-realization kernel inside it.

### A. Nonemptiness: norm-contact geometry and algebraic de Rham cohomology

A 45-parameter polynomial map
[
Psi_{m cyc}:mathbb A^{45}longrightarrowmathbb A^{44},
qquad (Q_1,Q_2,g_2,A,B)longmapsto Q_1^3+Q_2g_2+A^2-B^2
]
has a checked integral seed with full differential rank 44 and smoothness/regularity certificates. Its generic fiber supplies a smooth projective genus-four norm-contact curve on the cyclic threefold (u^3+H_t=0).

The proof then constructs a nonzero regular one-form on that curve, an explicit Gysin class, and a nonzero cup/residue pairing. The resulting bi-eigenclass vanishes on a specified off-graph affine open. Künneth decomposition and linear-functional extraction produce a nonzero vector in the generic symbol kernel.

This is not merely a numerical existence argument: the source describes exact integer seed certificates, a Dedekind-curve construction, Scheja–Storch trace regularity, explicit cocycles, and algebraic residue identities.

### B. Rigidity: complementary-prime (p)-curvature

The generic kernel is stable under the Gauss–Manin connection. A Fermat specialization and differential-minor stability preserve its rank. The proof then specializes at complementary primes:

- split primes (pequiv1pmod 6): the 36 tangent directions act strictly forward from (B_6) to (B_{12});
- inert primes (qequiv5pmod 6): the same directions act strictly backward.

An exact ((32,16)) incidence/fiber combinatorics argument forces the specialized stable subspaces to be simultaneously zero or full. Therefore the characteristic-zero generic kernel is either zero or the entire 48-dimensional frame. Since part A proves nonemptiness, it is full and contains the target symbol (X_0^3Y_0^3).

The solution explicitly credits `fqlx` for the two-prime (p)-curvature simplicity strategy. Preserve that attribution.

### C. Generic-to-target specialization and suspension

A generic rational primitive is first cleared of spatial and parameter denominators to obtain a polynomial PDE over the parameter ring. The chosen denominator may vanish identically at the target parameter. The proof handles this rather than assuming it away:

1. Choose a parameter line (t(s)=t_0+s(t_1-t_0)) to a point where the cleared denominator is not identically zero.
2. Factor its vanishing order (s^m) at (s=0).
3. Use the twisted parameter connection
   [
   \nabla_s(f)=\partial_s f-\frac53\frac{\partial_sH_s}{H_s}f,
   ]
   which commutes with the twisted-divergence operator and preserves regularity at (s=0).
4. Apply (\nabla_s^m), evaluate at zero, and divide by (m!) to recover a solution at the exact target.
5. Homogenize algebraically and apply the cited §2.8 cyclic suspension to obtain the six-variable certificate.

This is an unconditional pole-removal specialization argument, not a generic-open-set assertion.

## 3. Reusable algebraic de Rham library

The upstream PR describes a sextic-independent 20-module library under
`formal/lean/HodgeComputer/Constructions/CechDeRham/`. Its stated components include:

- finite-cover alternating Čech–de Rham complexes for separated schemes, functorial pullbacks, cup products, supported cohomology, Zariski excision and Mayer–Vietoris;
- local de Rham purity from permutable regular sequences, plus product purity;
- scheme-level algebraic de Rham Künneth, cup-product pushforward/projection formula, eigenspace collapse and dual-functional extraction.

The case solution identifies the Künneth/linear-algebra extraction lemma
`exists_ker_ne_zero_of_tensor_vanish` as a way to extract a nonzero kernel vector without invoking Poincaré duality. The PR description reports all 20 library modules compiled with zero compiler warnings. These are upstream-reported facts pending NIGHTFALL reproduction.

## 4. Transfer candidates — hypotheses before analogy

These are method-level connections only. None is a theorem transfer to Wyner common information, Körner common information, NIGHTFALL's product-space results, or the observability program.

| Mechanism | What would have to be reconstructed before transfer |
|---|---|
| Complementary-prime rigidity | An integral model; a connection-stable submodule; compatible good reductions at two complementary prime classes; exact rank preservation; and explicit opposing strict-growth operators on a finite incidence structure. |
| Twisted-connection specialization | A parameterized operator identity; a cleared polynomial equation; a controlled finite denominator-vanishing order; a connection commuting with the operator and preserving the local regular subring; and a nonzero factorial in the base field. |
| Čech–de Rham / purity / Künneth | A suitable separated scheme and finite affine cover; the required characteristic and regular-sequence hypotheses; explicit supported-cohomology maps; and a checked Künneth/pushforward construction. |
| Norm-contact / Gysin nonemptiness | A parameter map with a certified full-rank seed; smoothness and regularity certificates; a global class with a nonzero computable pairing; and an exact route from that pairing to the target kernel. |

**No direct Wyner/Körner claim.** The shared phrase “two-prime” does not identify either common-information functional. A possible NIGHTFALL research question is whether some finite-dimensional information operator admits two independently verifiable actions that force a zero/full invariant-subspace dichotomy. That is only a hypothesis. It needs a precise representation, candidate operators, a finite test, and a counterexample search before it belongs in a theorem statement.

## 5. Reproduction and adversarial audit plan

1. Freeze the upstream PR head/merge commit and the exact repository tree; hash `solution.md`, the 20 library modules, `Solution.lean`, the compiler lock, and verifier scripts.
2. Re-run the upstream protected verifier at the exact pinned Lean 4.36 environment; independently replay the named terminal theorem and audit the exact axiom list.
3. Independently reconstruct the 48-dimensional frame, all 36 forward/backward edge actions, the four-entry rank profile, and the two-prime dichotomy using exact finite-field arithmetic.
4. Attack the generic-to-target lift at denominator order (m=0), (m>0), target denominator identically zero, and parameter-line degeneracies; check the commutation and regular-at-zero lemmas independently.
5. Audit the norm-contact seed, Jacobian rank, smoothness, Artinian regularity, trace/residue identities, support-purity hypotheses, and Künneth extraction. Seek the smallest counterexample to each claimed local lemma.
6. Compare each construction with the cited classical ingredients and the source's own Chapter 3B/3D framework. Novelty belongs to the exact formalized construction and its scope only after dated prior-art review.

**Budget / stop rule:** first inspect the immutable upstream receipt and replay only the named dependency closure. Do not install a local Lean toolchain in the NIGHTFALL sandbox; repository instructions require the pinned GitHub Actions runner. Stop if source identity, compiler pin, or protected target cannot be recovered. No NIGHTFALL Lean port is authorized by this ingestion.

## 6. Provenance and attribution

- Case and solution authored in the `hodge-computer/sextics` project; PR #282 title: “Solve four-plus-two-residual (q = 1) with algebraic Čech–de Rham & Künneth library”.
- The PR description identifies `benediamond` as the proposal author and credits `fqlx` for the two-prime (p)-curvature simplicity strategy.
- The PR describes the work as prepared with AI assistance under contributor supervision.
- Upstream source: [full solution](https://github.com/hodge-computer/sextics/blob/main/data/four-plus-two-residual/solution.md), [PR #282](https://github.com/hodge-computer/sextics/pull/282), [technical guide](https://github.com/hodge-computer/sextics/blob/main/docs/03b-weighted-threefolds.md).
- NIGHTFALL ingestion status: **recorded, not independently replayed; no novelty or theorem-transfer claim.**

## 7. Next decisive experiment

The cheapest useful experiment is not a NIGHTFALL formalization. First recover the exact upstream PR head and run its existing immutable receipt verifier. If that succeeds, independently implement a small exact finite-field checker for the split/inert (32+16) edge-action dichotomy and compare its rank profiles with the Lean definitions. This isolates the most reusable and least geometrically entangled mechanism before attempting any cross-domain transfer.
