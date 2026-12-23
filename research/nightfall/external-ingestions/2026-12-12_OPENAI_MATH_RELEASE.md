# OpenAI Math — December 12, 2026 release ingestion (v1)

Attribution: OpenAI, December 11 manuscript editions, announced December 12. External claims, not NIGHTFALL authorship. Objective: recover all twelve release entries, source-bound proof scopes, high-leverage transfer and independent audit plan. Snapshot [0a7d702ba75db81ba09de7600adeefcd637588c1](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1), tree af2469e86b22f8630945633eb306d60c2b5c0575. [Announcement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#december-12-2026) blob 625716cdfab87067c28ef592cdc9d23507ffe108; [catalogue](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/CONTENTS.md#family-382) blob e8bb2694a12b67458f60f2f4fe7b039e113f2893. All 12 manuscript README sources fetched at snapshot; selected TeX introductions and four Lean solution endpoints inspected. No PDFs, source code, or third-party dependencies vendored. No independent kernel/Comparator replay, full mathematical review, or same-day priority audit performed. Treat announcement as upstream proof claims, not independently established truth. Upstream [formalization catalog](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/formalization.yaml) explicitly says review status unchecked. No promotion of local conjectures or priority claims.

## Claim registry

### 382 — Arithmetic tensor geometry

- Source: [abstract and citation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md) (blob eb8f8bab8b4d80b6169caa324271ba1ae3c5320d); [preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf); [TeX source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex).
- Upstream claim: Planar shared-index cost = half convex-hull perimeter × log₂ alphabet size. Under subexponential sums of local restrictions of wire products, simultaneous vanishing relative Euclidean error and 2^q-divisible error with o(q) fractional places, some summand has cost ≥ nw−o(n). Unit equilateral shared bit: 3n/2−o(n).
- Formal scope: General tensor bound not covered by Comparator.
- Transfer / next test: Transfer to tensor-code observation, correlated-output simulation and geometric certificate costs; test exact model of local restrictions and both error channels.

### 382 — Adelic comparison for tensors and Hodge filtrations

- Source: [abstract and citation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/README.md) (blob 6ea272fa90f3d4d8d6c2043bff2d0427adf26c94); [preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf); [TeX source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex).
- Upstream claim: Totally imaginary number field: additive global H and distributions of local P_v with P_v(T)≤H(T)+λ log F_v(T); weighted expected P_v−H sum ≥0. Height bounds aggregate gap. Under H1 hypotheses, common embedding pair for bounded filtration tests along fixed ultrafilter.
- Formal scope: Not covered by Comparator for general comparison or Hodge filtrations.
- Transfer / next test: Product formula as certificate budget across representations; distinguish expected local gaps from pointwise equality.

### 382 — Monodromy and algebraic relations among periods

- Source: [abstract and citation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/README.md) (blob 8bbf2eab76b595615b9cd27bee8470e95c439bdd); [preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf); [TeX source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex).
- Upstream claim: For specified compatible Betti/de Rham/2-adic systems, connected monodromy descends to Q; polynomial relations on period matrix hold on its full orbit. Orbit dimension bounds transcendence degree. Non-CM elliptic curve four periods/quasiperiods algebraically independent.
- Formal scope: General monodromy theorem not covered by Comparator.
- Transfer / next test: Orbit saturation and annihilator/rank certificates; verify compatibility, rational descent, and uniform bounds for conjugate tests.

### 382 — Schanuels conjecture

- Source: [abstract and citation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/README.md) (blob 60cb2599790f10babbb8308891778a6e57c2d72b); [preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/paper.pdf); [TeX source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex).
- Upstream claim: trdeg_Q Q(z,exp z)≥rank_Q z. Claims joint independence e,π,log π,e^π,π^e, strong four exponentials, decidability of real exponential field via Macintyre–Wilkie.
- Formal scope: Schanuel and selected corollaries have Comparator targets; real exponential field decidability not covered.
- Transfer / next test: Compare prior NIGHTFALL Schanuel attempts: period representation z=∫du/u, orbit estimates, local germ/vanishing-order bounds; do not conflate distinct proof routes.

### 382 — The Mumford Tate conjecture for abelian varieties

- Source: [abstract and citation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/README.md) (blob f70f972daa6f926752fb0020be3b494d695ccd58); [preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/paper.pdf); [TeX source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/build/main.tex).
- Upstream claim: Connected ℓ-adic monodromy equals Mumford–Tate after extension to Q_ℓ; full H¹ period matrix has trdeg equal to group dimension; extension to 1-motives over finitely generated subfields of C.
- Formal scope: Mumford–Tate not covered by Comparator.
- Transfer / next test: Orbit lower bound plus Hecke-point interpolation; audit specialization and upper bound before reuse.

### 382 — Algebraic independence of odd zeta values

- Source: [abstract and citation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/README.md) (blob 5b982630d237a42d645c360646825df20a312097); [preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf); [TeX source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/build/main.tex).
- Upstream claim: π and odd ζ values jointly algebraically independent over Qbar; Hoffman words in 2,3 basis over Q and Qbar; Zagier weight dimensions generating function 1/(1−t²−t³).
- Formal scope: HoffmanBasis, ZagierMZV and RiemannZetaValues targets reported.
- Transfer / next test: Mixed Tate period orbit and graded dimension; distinguish algebraic independence from RH.

### 382 — The conjectures of Leopoldt and Gross Kuzmin

- Source: [abstract and citation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/README.md) (blob 5d477eede63a72ffae828ad767075a517957ed8f); [preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf); [TeX source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex).
- Upstream claim: Normalized log_p p=0; Q-linearly independent p-adic logs of algebraic numbers algebraically independent; relation ideal generated by rational linear relations; regulator and local norm rank formulas; Gross leading term and p-adic four exponentials claimed.
- Formal scope: PadicLogarithms targets; Gross leading-term formula not covered.
- Transfer / next test: Kernel/ideal equivalence and rank observability; exact hypotheses on normalized logarithms.

### 382 — The p adic Schanuel conjecture

- Source: [abstract and citation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/README.md) (blob cdc920f6c400c02e54d8079543d964b70b8bcbb0); [preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/paper.pdf); [TeX source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex).
- Upstream claim: All primes, arguments within open exp convergence disk: trdeg≥rational rank; discrepancy span rank equal rational rank. Manuscript also claims local dimension formula for arbitrary arguments and finiteness of specified low-rank graph points.
- Formal scope: PadicSchanuel targets for rank and bound; local graph dimension formula not covered.
- Transfer / next test: Compare arithmetic arcs, Kummer packets, cross-place coupling, residue-rank obstruction. No extension outside convergence disk.

### 383 — The abc conjecture

- Source: [abstract and citation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/README.md) (blob dcaff17a43081d932c765a8fca0c333842d44b19); [preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf); [TeX source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex).
- Upstream claim: For ε>0 explicit c/rad(abc)^(1+ε) bound; least multiplier computable for rational ε via finite strict cutoff; number field abc and higher-sum variants.
- Formal scope: EffectiveABC, ClassicalABC, SharpHigherABC, MinimalFourTermException targets.
- Transfer / next test: Universal inequality → finite exact optimizer certificate; cutoff is enormous, computability not practical efficiency.

### 383 — Vojtas conjecture and strong Bombieri Lang

- Source: [abstract and citation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/README.md) (blob d942ac68300916fa5f8f694defa9d0f4c039420c); [preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf); [TeX source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex).
- Upstream claim: Effective truncated height for bounded-degree points, coefficient-one log root discriminant, algorithmic exceptional locus/constant; geometric Lang and strong Bombieri–Lang, integral finiteness. Paper claims uniform genus/field curve point bound.
- Formal scope: TruncatedVojta, EffectiveVojta, UnboundedVojta targets; scope explicitly excludes uniform curve point count.
- Transfer / next test: Revisit conditional polynomial injection/surjection results only after matching exact Bombieri–Lang/Vojta hypotheses and proof review; do not remove conditional labels now.

### 383 — Effective Zilber Pink for mixed Shimura varieties

- Source: [abstract and citation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/README.md) (blob 0a55b4317738bd86a9dcfae838c5cd71cad48164); [preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf); [TeX source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex).
- Upstream claim: Fixed embedded complex mixed Shimura variety: computable total-degree bound of optima; effective list on algebraic canonical model at congruence level including reducible input, defects and special closures.
- Formal scope: EffectiveZilberPink targets.
- Transfer / next test: Finite-to-global enumeration via defect and stopping bounds; preserve fixed immersion and field assumptions.

### 384 — The extended Riemann hypothesis for Dedekind zeta functions

- Source: [abstract and citation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/README.md) (blob 10a0a62f8c44ed750c832eab601e294a4b28c2e1); [preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf); [TeX source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex).
- Upstream claim: Every critical-strip zero of Dedekind ζ_K lies on Re s=1/2 for all number fields; RH, primitive Dirichlet GRH, finite-order Hecke zeros and Artin zeros/poles on line. No assertion that Artin poles on line are excluded.
- Formal scope: ExtendedRiemannHypothesis and HeckeArtin targets.
- Transfer / next test: PHASESHIFT comparison: upstream Stepanov/Bombieri-style multiplicity with tensor instead of determinant, weighted prime count; independent arithmetic construction ≠ RH-dependent equivalence. Keep PHASESHIFT status unchanged until audit.

## Shared mechanism: source-stated dependency graph

[November 24 Euclidean tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#november-24-2026) → arithmetic tensor geometry → adelic comparison → monodromy/period orbit → Schanuel, odd zeta values and Mumford–Tate. Effective Vojta → effective abc (plus a separate abc argument). RH manuscript invokes a Stepanov-style weighted prime-counting method using tensor multiplicity; its exact dependency on the broader tensor infrastructure must be checked, not inferred solely from announcement. The key reusable candidate is multi-place additive measurement with a height-controlled deficit, then orbit/rank obstruction. Under the paper's hypotheses, summing local nonnegative gaps gives a budget; this resembles NIGHTFALL observation/rank and certificate transport, but no identification has been proved. Cheapest discriminating experiment: derive the scalar product formula and test diag(1,p^m) as a two-factor example, separating ordinary rank, reduction rank, and valuation. Next compare equilateral shared-index cost with cut constraints and check the mixed-error quantifiers. Do not generalize planar geometry to arbitrary metrics without proof.

Inspected TeX sources (abstracts/introductions only): arithmetic tensor geometry blob 0a77d073455e0aad605714aed0fc009598b633a6; adelic comparison c9f3e651efefe398c041b98ee0825b394d040f81; monodromy 0c1be1d57179eb955a60112bd16245e8c94ee281; Schanuel 9ddb079dc07683b380f3edb9236fa53b34b0eeb8; ERH d2783a3cb8cda729d9eec750c3a06c4036ba12ce. The Schanuel introduction separates algebraic endpoints (Kummer orbit spanning) from transcendental endpoints (nearby algebraic branches, height-controlled saturated lattices and truncated vanishing orders). This is the proof route to audit, not an independent proof by NIGHTFALL.

## Formal evidence inventory

Source scope guides: [382](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) fda2e1a45472986b29b51ec52db4eb5a02de941c; [383](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/383.md) 645b11f99313528033f68e99a8a74b5211fd3214; [384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) 24f6658bd9f95773b93de399c0a75d5659f6093f. The docs list many additional endpoints, including curve-period approximation and subspace theorems. This is a scoped inventory, not complete coverage of every listed declaration. Challenge files contain deliberate sorry placeholders; do not mistake them for solution proofs, nor infer validity from their presence. JSON maps target statements to distinct solution modules and allowed axioms. Nine configs inspected, 28 named targets, all allow only propext, Classical.choice, Quot.sound. Several explicitly set enable_nanoda false; permitted axioms are a configured policy, not an observed successful axiom audit.

| Config (pinned) | Blob SHA | Solution module | Targets |
|---|---|---|---:|
| [Schanuel](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/Schanuel.json) | 489851a46b12065cf380be052d45346804175b9e | OAI.NumberTheory.Transcendence.Schanuel | 1 |
| [PadicSchanuel](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PadicSchanuel.json) | 58e09dac4c63019a15aba4f35911d8e3875759a4 | OAI.NumberTheory.Transcendence.PadicSchanuel.Theorem | 2 |
| [HoffmanBasis](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/HoffmanBasis.json) | 42b7e8e37b6612eb60323c5cd28c5c268a512fc3 | OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis | 3 |
| [PadicLogarithms](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PadicLogarithms.json) | 9cbd2fad779c597b79ba3ac635a945d4e45eee33 | OAI.NumberTheory.Transcendence.PadicLogarithms.AlgebraicIndependence | 6 |
| [EffectiveABC](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveABC.json) | 4fc482422d10f574a9c2c9d1c7af2d7a5b4f0217 | OAI.NumberTheory.ABC.Effective.Main | 6 |
| [TruncatedVojta](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/TruncatedVojta.json) | 92f3af0421dbafc29bd33cfd2dc0e4a2668608ad | OAI.NumberTheory.Vojta.Main | 3 |
| [EffectiveZilberPink](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveZilberPink.json) | 031cb68c5b8ca9696b086965b722b94200bc9e7b | OAI.AlgebraicGeometry.ZilberPink.EffectiveTheorems | 2 |
| [ExtendedRiemannHypothesis](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ExtendedRiemannHypothesis.json) | 82f4a13d3f0837cae1b6c51527cd433a0cf0aa8d | OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures | 3 |
| [HeckeArtin](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/HeckeArtin.json) | 0df263f1ae5557c17e72b01b52078ffb375e6a50 | OAI.NumberTheory.ExtendedRiemannHypothesis.Main | 2 |

Inspected solution endpoint source: [Schanuel](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean) c0a1396a7eed445c1ce97a59ffd319656b271d24 calls Schanuel.Conjecture.holds; [Proof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Proof.lean) 8e1d1f069a6ad55b96c0fb370e03d6fa487b35cd imports extensive rank, calibration and transport modules. [p-adic endpoint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean) 6d3cdf6ea8db0d320de015cd135993e3a9a322d3 reduces to NoScaledCounterexample and rank obstruction. [RH/GRH/ERH adapter](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean) f6bed7af5853dd363e17084382ad94a6ee6f7b09 specializes Artin and uses analytic continuation uniqueness; audit existence and agreement, avoiding Mathlib Dirichlet-series junk values outside convergence domain. [EffectiveABC](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean) 54bc839c9f96ff70380a2b1e63d991c713590ed8 reduces log radical bound to line nonvanishing and one-target theorem; strict cutoff then supplies finite search. No transitive dependency closure or axiom audit completed. Comparator scope explicitly does not cover general tensor/adelic/monodromy, Mumford–Tate, real exponential decidability, Gross leading term, p-adic local dimension, or uniform curve point counts. Paper-level status must not be inherited from selected endpoint status.

## Reproduction and independent challenge

[Lean README](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/README.md), [Comparator README](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/README.md), toolchain Lean 4.34.1 (blob ba8ebf2dbaf6a668cd2a0e086186d6d569b69ff5), [Lake config](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lakefile.lean) 8c6abf3b2d83b7f9240b97fa5c0354150d2896c5 pins Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 and multiple external libraries with version-checked patches. Full library may hit vm.max_map_count; upstream documents mmap workaround. Preserve manifest and patches. Install comparator, landrun and lean4export and record their versions; in clean checkout:

```sh
git checkout --detach 0a7d702ba75db81ba09de7600adeefcd637588c1
cd lean
lake update
lake exe cache get
lake env comparator ComparatorChallenges/Schanuel.json
lake env comparator ComparatorChallenges/ExtendedRiemannHypothesis.json
lake env comparator ComparatorChallenges/EffectiveABC.json
lake env comparator ComparatorChallenges/PadicSchanuel.json
```

These are proposed replay commands derived from upstream instructions, not executed. Audit B: compare expanded endpoint types to original problem, inspect actual solution imports and transitive axiom closure, record exact exit statuses/logs, and separately audit bridge from source paper to endpoint. Start with one target, not full library. Stop on missing dependency, version drift, resource limit, or type mismatch. Reserve exploratory effort for a counterexample to transfer (especially correlated tests and mixed errors). No independent result certified until fresh replay and nonauthor mathematical scrutiny. Novelty/significance gate needs contemporaneous external literature comparison; no original or competitive record claim made here.

## Priority and portfolio impact

Announcement acknowledges [Alpöge's December 7 claim](https://x.com/__alpoge__/status/2130080183470411888) and [Lean statements archive](https://alpo.ge/statements_only.tar.gz) for families 383–384. ERH paper disclaims priority and describes its route as independent; this is upstream attribution, not an independent determination. Do not treat a statement-only archive as proof. Preserve earlier NIGHTFALL conditional PHASESHIFT results and failed Schanuel attempts; mark this release as a competing upstream claim, not a retroactive local accomplishment. Reassess conditional number-theory reductions only after exact hypothesis matching and independent verification. Closest external reference checked this session is the pinned source announcement, catalogue, scope guides, selected TeX and Lean endpoints above. Best independently verified new construction/bound: none in this ingestion. Remaining gap: dependency replay, source-to-paper mapping, priority and transfer proofs.
