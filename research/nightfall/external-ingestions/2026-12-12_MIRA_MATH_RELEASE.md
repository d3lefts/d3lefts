# Mira mathematical release — external ingestion

Date: 2026-12-12. Revision 1. Attribution: Mira / Mira Cult, with AI assistance disclosed by the release announcement. This is an external source register, not NIGHTFALL authorship or an endorsement of every theorem. Scope is the 18 linked result packages in the announcement (the beeper package has two machines), not the entire larger public index. The announced 16 papers and monograph are not separately reconciled against PDF inventory; the degree-definition package is located, but a separate monograph file has not been located. No binary files or machine tables vendored.

- Source snapshot: [Mira-Cult/math @ f2954b0fe94cafe25e3cf38589cd565d60e69d44](https://github.com/Mira-Cult/math/tree/f2954b0fe94cafe25e3cf38589cd565d60e69d44), tree eed6b7ab47b00c19fb18545b8fab0455db0caaa6. All 18 README paths fetched at this commit.
- [Full index](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/README.md) · [license](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/LICENSE.md). Original Lean MIT, original writing/figures CC BY 4.0; third-party and machine-specific terms retained. Summaries below are independently worded; source links, attribution and scope retained. Do not redistribute unlicensed machine tables.
- Evidence level: source metadata, statements and selected verification guides inspected. No independent full mathematical proof review, local Lean build, exact checker execution, external referee acceptance, or same-day independent global-priority comparison in this ingestion. No claim promoted to independently certified or competitive record.

## Headline proof: Krzyż receipt and revision binding

[Upstream replay receipt](https://github.com/Mira-Cult/math/pull/37#issuecomment-7652484210), posted 2026-12-12 13:33:01 UTC by mira-emmy, reports clean archive commit `acbabeb7bda3aaea99499775173ad1677e568482`, Lean directory tree `2f20dad9303b0562db75c5473b3df69f3bd9e8be`, Linux x86-64, run 13:13:28–13:25:02 UTC. Lean 4.35.0 revision eb6cafb7290e8bd5f2937522d8d804f58f02bafc; Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Reported pass: dependency cache, 3858-job build, expanded endpoint audit, fresh kernel replay. Reported axioms for Krzyz.krzyz, Krzyz.coefficient_maximum and Krzyz.closed_bound: propext, Classical.choice, Quot.sound. [Audit.lean](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/analysis/krzyz/lean/Audit.lean) inspected: explicit disk differentiability, nonvanishing and strict modulus, normalized derivative, bound and iff equality; blob c8155db6464729003e7eb0eae5ba4c4828ddac1f.

The current Lean tree is `4eae8909bdbb46dd3b6a1dd94c313cf075e198a6`, not the receipt tree. [Five-commit comparison](https://github.com/Mira-Cult/math/compare/acbabeb7bda3aaea99499775173ad1677e568482...f2954b0fe94cafe25e3cf38589cd565d60e69d44) returned only a README update and MIT usage example Reuse.lean within the Lean directory, no modification of the core proof files. Do not claim fresh replay of the later tree. Independent replay target is the exact receipt commit first, then optional current example. Commands from notes/analysis/krzyz/lean:

```sh
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
lake env leanchecker --fresh --verbose Krzyz
```

Prior-art leads from upstream: Krzyż's original 1967–68 problem; Krushkal 2022 DOI 10.1007/s10958-022-06192-1 and 2025 survey arXiv:2507.19767; Wikström arXiv:2610.15206v2; MacDonald arXiv:2605.08411v2; Stupin arXiv:2504.10223 (v1 all-order claim withdrawn in v2; v7 first three orders). These are leads, not independently read this session. Upstream disclaims priority.

## Claim registry and transfer hypotheses

Each entry records source, exact scope, evidence status, operator and proposed transfer. Transfer hypotheses are not proved identifications.

### KRY — Krzyż coefficient conjecture

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/analysis/krzyz/README.md), blob `1e88a2f92032815c474da3f55ec415082095e4b2`.
- Claim: All n≥1: |a_n|≤2/e for zero-free disk holomorphic f with |f|≤1; equality iff f(z)=ζ exp(−(1−(εz)^n)/(1+(εz)^n)), |ζ|=|ε|=1. Interior modulus-one case is constant.
- Evidence: Upstream fresh kernel receipt + expanded endpoint inspected; no NIGHTFALL replay.
- Operator / transfer / next test: Herglotz atoms → extremizer selection → inverse phase map → nonnegative deficit and rigidity; audit selection and slit/period identities; replay pinned theorem.

### BTP — Borel two-point sets

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/geometry/borel-two-point-sets/README.md), blob `5a8c400cd5a399b02a32d3c0fab5f13d209957b6`.
- Claim: Borel two-point set cannot have σ-finite H¹; existence remains open.
- Evidence: Written proof claimed; not independently audited.
- Operator / transfer / next test: Incidence change of variables and positive Laplacian kernel; transfer to rigidity from low-dimensional observations.

### TAI — Tall analytic ideals

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/set-theory/tall-analytic-ideals/README.md), blob `c7cf93ae8ace78795c382e360cf42217efcb1769`.
- Claim: No proper tall analytic ideal containing finite sets has hereditary positive pair-Ramsey property.
- Evidence: Upstream Lean endpoint TallIdeal.noTallAnalyticRamsey reported; no local replay.
- Operator / transfer / next test: Analytic witness trees, reservoirs, finite-cover argument; adversarial path selection and certificate obstructions.

### ZRU — ℤ-Ramsey ultrafilters

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/set-theory/z-ramsey-ultrafilters/README.md), blob `5d02949b342c8d23e5fa29975a54783ff633cdcf`.
- Claim: Nonprincipal translation-invariant pair-Ramsey ultrafilter has a distinct-distance member and is selective/P-point; existence not proved.
- Evidence: Upstream Lean reported; no local replay.
- Operator / transfer / next test: 3-adic coloring → sparse member → distance-injective coding of arbitrary pair tests; transfer to observation injectivity.

### SID — Sidorenko counterexample

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/combinatorics/sidorenko/README.md), blob `40be4a7415abcb9b888054f4215ad23a628db4af`.
- Claim: 12 vertices, 20 edges; regular simple host p=2^−182015 and t(H,G)<(1−2^−12598)p^20. Minimum open.
- Evidence: Written proof + finite profile checker upstream; not independently replayed.
- Operator / transfer / next test: Signed correlations → affine equations over characteristic two → deterministic host; test exact profile verifier and error bound.

### UC — Union-closed families

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/combinatorics/union-closed-families/README.md), blob `9fc2fc0c1bad4ab4f514c11f9be8957913d19c9b`.
- Claim: Maximum element frequency >0.4010002; claimed infimum lower bound 721800401/1800000000; 1/2 open.
- Evidence: Written reduction + integer checks upstream; no replay or global record audit.
- Operator / transfer / next test: Variable-strength resampling, four-orientation entropy inequality; test integer certificates and transfer to correlated information.

### C7 — Shannon capacity of C7

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/combinatorics/shannon-capacity/README.md), blob `06f58bbcbc291a37042a20a8ada8cd67f069cd29`.
- Claim: Θ(C7)>3.258849407268533348890148094957 from 300-coordinate construction; exact capacity open.
- Evidence: Written asymptotic proof + finite checker with five pinned inputs; no replay or global record audit.
- Operator / transfer / next test: Separated partial words, shared anchor fillings and weighted stationary counting; compare strong-product and tensor-code constructions.

### NPA — Planar NPA graph classes

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/combinatorics/planar-npa/README.md), blob `0894010c6ddc6a46069b3b9c5917fec87c094038`.
- Claim: P_k=L_k∩boundary-planar for k≥1 with full cyclic boundary rotation; repeated labels allowed; not SDP equality.
- Evidence: Written proof; not independently audited.
- Operator / transfer / next test: Compare graph-class generators and boundary interfaces with tensor/circuit deletion; no inference of SDP equivalence.

### GSE — Gabow serial symmetric exchange

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/combinatorics/serial-symmetric-exchange/README.md), blob `aa11f63e783755689cd5f220d0c15f422522fc61`.
- Claim: Branch-width ≤3 matroids admit serial symmetric exchange with prescribed basis occurrence last; unrestricted open.
- Evidence: Written proof and code guide upstream; not audited.
- Operator / transfer / next test: Branch decomposition and interface state gluing; test overlapping bases via labeled parallel extension.

### BH — Greedy B_h sequences

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/combinatorics/greedy-bh-sequences/README.md), blob `3951c88df6c9250e7efc2dd1a8473f804c63fbfd`.
- Claim: Fixed kth positive term eventually quasipolynomial of exact degree k−1 on every residue; least eventual periods unbounded.
- Evidence: Written proof + exact arithmetic programs upstream; not audited.
- Operator / transfer / next test: Parametric discrete constraints; compare algebraic-event and finite-to-eventual proof operators.

### LOOP24 — Centrally nilpotent loops order 24

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/nonassociative-algebra/nilpotent-loops-order-24/README.md), blob `13b259ed6e6859e5e854f15588da1ae3070f86c4`.
- Claim: 3,403,607,706,035,071,755,872,769,704,415,660,764,414 isomorphism classes, not isotopy.
- Evidence: Exact counting program code/count_order24.py upstream; not replayed.
- Operator / transfer / next test: Central extensions, Burnside orbits and flags remove multiplicity; audit all center strata and compare quotient/automorphism counting.

### FO2 — Positive two-variable logic

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/logic/positive-two-variable-logic/README.md), blob `cd8441138f65f92e920805a0010b35b63e0ad384`.
- Claim: Fixed letter predicates and order only: NFA positive nonseparability NL-complete; with successor positive separation undecidable even one predicate; order-only monotone FO² has positive FO² equivalent.
- Evidence: Written proof; not audited.
- Operator / transfer / next test: Positive observation preorder and representability; compare finite observation and expressiveness separations.

### DYN — Dynamic regular languages

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/logic/dynamic-regular-languages/README.md), blob `7f5c113860475973253cc18b938d2f267ac38ee0`.
- Claim: All regular languages under single-slot writes/erasures; unary auxiliaries, one existential witness per unary update, quantifier-free answer update; negation allowed.
- Evidence: Upstream Lean reported; no local replay.
- Operator / transfer / next test: Automaton transformation rank drops and witness compression; compare compositional recertification and observation complexity.

### C3 — Three-variable counting logic

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/logic/three-variable-counting/README.md), blob `634ef18c97cc0bae9789ab655900da47b8644991`.
- Claim: For adjacent finite orders of n+1,n+2 elements, order/successor/endpoints, threshold cap 1≤t≤n, √(n/t)≤s₃(n,t)≤56√(n/t); numeral threshold uncharged.
- Evidence: Written proof; not audited.
- Operator / transfer / next test: Truncated distance tables; cutoff d'ab=max(dab,dau+dub+k); compare information cost and exact observation lower bounds.

### COH — Cohomological consistency

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/logic/cohomological-consistency/README.md), blob `6349d3ca6e6e9f92369791dcccc6049d3695d033`.
- Claim: n≥2,r≥3: exact worst-case common-support separate-prime-field width r−1+max_{p≤n prime} L_p(n), L_p(n)=max{p^j:j≥0,p^(j+1)≤n}; optimal general integer width and binary sharpness open.
- Evidence: Written proof uses external WNU/CSP and structural results; not audited.
- Operator / transfer / next test: Shared support, separate witnesses, field-sensitive obstruction; compare quotient/span/nullity, local-to-global gluing. Do not equate integer and field certificates.

### TD — Three-block Turing degree definitions

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/logic/turing-degree-three-block-definitions/README.md), blob `7477f5f7ac9e1f2bb60efe4397fe65b45c36f404`.
- Claim: Uniform parameter-free Π₃ from convergent computable binary approximation; two distinct low degrees indistinguishable by both two-block polarities; hyperarithmetic degrees Π₃ and Σ₃ definable. Upstream also claims invariant lightface coanalytic/analytic relation compiler.
- Evidence: Conventional proof with internal nonauthor review; imported formal rigidity does not formalize new result. Separate monograph artifact not located.
- Operator / transfer / next test: Wrong-candidate tests and indistinguishable pair lower bound; compare observation complexity and universal certification.

### ORD — Graph clocks / ordinal calibration

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/notes/logic/arithmetic-clock-calibration/README.md), blob `7439c38e9bb9edfa9d0f039672e05dbd037a65d4`.
- Claim: Specified full finite-order arithmetic calculi: sharp well-order calibration and successive separations; primitive-recursive order reaches union Zω limit but canonical well-foundedness unprovable there.
- Evidence: Written proof plus scoped Lean operational/notation checks; no aggregate replay.
- Operator / transfer / next test: Proof → reader → history-tree rank budget; compare knowledge beyond enumeration and finite-to-infinite certificate transport.

### Z2B — Two compact Z₂ beepers

- Source: [README](https://github.com/Mira-Cult/math/blob/f2954b0fe94cafe25e3cf38589cd565d60e69d44/turing-machines/z2-graph-clock/README.md), blob `921d2d5b31262cca7be17ce2abccc0175a94ad29`.
- Claim: Blank-tape marked-transition recurrence: 93 arms/18 states/13 symbols and 94/18/12. Written nonprovability in full Z₂ without Choice, Z₃ upper proof. Not ordinary halting or minimality.
- Evidence: Written machine-to-clock proof and selected Lean lemmas; not end-to-end machine independence formalization.
- Operator / transfer / next test: Exact tables → clock refinement → ordinal separation; use finite trace checks only for implementation, not recurrence.

## Independent audit plan and stop rule

Objective: recover source-bound mathematical mechanisms before reusing them. Feasible set: exact published assumptions, current accessible connector text and upstream receipts. Baseline: the pinned source and replay receipt above; no independent proof bound established here. Priority A: clean Krzyż replay, expanded type/axiom comparison and audit of extremizer selection; success requires independent exit-zero receipt with toolchain, source and artifact hashes. Priority B: C7 exact finite checker (verify five input hashes; independently audit asymptotic weighted filling), then C3 cutoff recurrence and DYN one-witness endpoint, TD wrong-candidate compiler, COH common-support versus integer distinction, NPA generator inclusions. Priority C: exact Sidorenko profile/error reduction, UC integer inequality check, loop24 independent orbit count, other claims. Reserve exploratory effort for counterexamples to transfers; a finite pass does not establish universal proofs. Stop at missing dependencies, unavailable compute, proof mismatch or incomplete evidence; preserve reproducible command and failure. Novelty requires dated external literature search and significance requires improvement beyond verifier error. Competitive record requires independent current comparison and human approval. No submission, referee contact, or claim of original NIGHTFALL result authorized by this ingestion.
