# DX Research Group intake and GLN proof-value dependency trace
**2026-12-30 UTC — NIGHTFALL Research**

## Provenance and verification boundary

External source: T. J. Barton and DX Research Group, [ProjectDXAI/math](https://github.com/ProjectDXAI/math/tree/fb8786da5117799d90b64585afa036b58f1a3552), exact commit `fb8786da5117799d90b64585afa036b58f1a3552`. Complete Git tree inventory: 794 entries, 694 blobs (344 under Lean, 226 papers, 99 verifiers, 16 certificates, nine other files); source focus is Papers III, V, XXV, XXXIX, XL, XLII and XLV plus the GLN certificates and bare Lean leaves. All 38 selected blobs (895,111 bytes) match the pinned Git blob IDs; `source-manifest.json` also records SHA-256. Code is upstream MIT-licensed and papers/documentation CC BY 4.0; this intake links to the originals rather than copying their content.

## Main independent finding: actual RH proof dependencies

Paper XLV reports a standalone, closed cone exported from MIT's GLN verification at upstream commit `2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474`. Its root is [GaussianFoundations.Main.riemann](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/RiemannHypothesisAndCodes.lean), of stock Mathlib type `_root_.RiemannHypothesis`. The upstream source retains the witness 70 in [CostComplexityMeasures/ApproximateSpans/TensorProduct.lean](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/CostComplexityMeasures/ApproximateSpans/TensorProduct.lean#L17-L27).

NIGHTFALL downloaded the [standalone release asset](https://github.com/ProjectDXAI/math/releases/tag/gln-rh-cone-20261229), independently matched its SHA-256 `d32161ec0aa7e4d6b500f515a3621d4ffd93ef752bb74da95a4e4446cb006ed0` and exact 215,017,749 compressed bytes. Decompressed length is 1,297,708,267 bytes and 23,794,773 NDJSON lines. Metadata declares Lean 4.34.1, lean4export 3.1.0, 22,927,371 expression records. Source inventory lists 649 distinct modules.

Our independent C++ scanner `trace.cpp` propagates explicit constant references through expression constructors and declarations. Unlike an import graph, each edge in the recorded paths is a constant reference in the **proof/definition value** of its parent (all marked V, no type-only links). For example:

* RH → Join.weilBound → instFirstChargedBitModelsExist → Cube.initialChargedBitModelsExist_of_seedClaim → Cost.nonempty_complexityMeasureFamily → Cost.Sizes.complexityMeasureFamilyOfSizes → Sizes.isComplexityMeasure_limit → Sizes.exists_within → MLe.mul → HasComplexityLe.mul → Built.mul → Made.mul → Made.bilinear → HasBoundedExpansion.kronecker → near_kronecker.
* The other branch from Sizes.complexityMeasureFamilyOfSizes runs via Sizes.product → HasComplexityLe.product → Built.each → HasBoundedExpansion.product.

The exact name IDs and all three routes are in `named_paths.txt` and `paths.txt`. This establishes real proof-value reachability from the stock RH theorem to the transference, expansion and coefficient product-formula endpoints NIGHTFALL previously strengthened. It does not claim that the 10 witness changes the final RH statement, that the old proof needs fixing, or that our replacement has already been integrated upstream. Since the GLN witness enters an existential asymptotic argument, the concrete downstream effect must be quantified before claiming an improved Weil estimate.

NIGHTFALL's [independently mechanically verified tensor transfer](https://github.com/d3lefts/nightfall-gln-tensor-transfer/tree/5839f0d7f04ab29d34d022d5eac861ea94f7e597) provides explicit 4/10 and symmetric 10 log-height cutoffs, and a separated-budget finite arithmetic refinement. The actual exported dependency paths are a new correspondence result, not a claim of priority or original RH proof.

Reproduction:
```sh
curl -fL https://github.com/ProjectDXAI/math/releases/download/gln-rh-cone-20261229/RH-solution.ndjson.zst -o RH-solution.ndjson.zst
sha256sum RH-solution.ndjson.zst
zstd -dc RH-solution.ndjson.zst > RH-solution.ndjson
g++ -std=c++20 -O2 trace.cpp -o trace
./trace RH-solution.ndjson
```

## Other directly relevant work

* [XLII](https://github.com/ProjectDXAI/math/tree/fb8786da5117799d90b64585afa036b58f1a3552/papers/42_constantterm_gln_challenge_specification_audit): distinguishes specification/definition-body nonvacuity checks from proof replay; audits 3,858 comparator obligations. XLV supersedes its naive target-sharding projection: 23 of 29 primary cones exceed the pinned 2^30 app arena even as individual shards. We independently recalculated all 29 reported lower-bound rows and the 253,750,997 spare app slots for the proposed reallocation; the original 99 GB census itself was not independently re-run.
* [XXXIX](https://github.com/ProjectDXAI/math/tree/fb8786da5117799d90b64585afa036b58f1a3552/papers/39_global_langlands_function_fields_audit_and_simplification): audits Jihao Liu's two function-field monographs. DAG reachability plus replacement of two convenience citations reportedly removes a 301-page orphan block in v1. This is a useful dependency/coverage methodology, not proof of every arithmetic theorem; v2 is shorter and separately audited.
* [XXV](https://github.com/ProjectDXAI/math/tree/fb8786da5117799d90b64585afa036b58f1a3552/papers/25_closed_independent_duality_quotient_matroids_and_edmonds_intersection) and [XL](https://github.com/ProjectDXAI/math/tree/fb8786da5117799d90b64585afa036b58f1a3552/papers/40_offdiagonal_quotient_matroid_filtrations_and_shell_refutations): filter a representable matroid's relation space by bounded circuit support. The quotient preserves local ranks up to k+1, because any relation on a set of at most k+1 coordinates decomposes into circuit relations supported in that set. Compare NIGHTFALL's obstruction ideals and certificate-width filtrations. XL closes an arithmetic envelope under stated admissibility, not every outstanding matroid-to-envelope hypothesis.
* [III](https://github.com/ProjectDXAI/math/tree/fb8786da5117799d90b64585afa036b58f1a3552/papers/03_coalescence_fibring_and_tomography): entropy fibring via bijective shear separates information lost in fibers from a non-homomorphic carry; complementary matrices built from Prouhet–Thue–Morse parity preserve lower-order moments. These are directly relevant to NIGHTFALL's observation-collision and marginal-recovery formalism.
* XLV's finite local/global conjugacy example is a valuable exact obstruction: for two diagonal phase representations of (Z/4Z)^2, we independently found a pairing-preserving even permutation for each of 16 elements but a unique odd common matching across all elements, testing all 48 pairing-preserving permutations. Distinct character lines force a simultaneous conjugator monomial; diagonal scalings preserving the hyperbolic pairing have determinant +1. Pointwise invariants cannot determine a global SO(6) class. The formal leaf proves the finite phase/permutation claims, not an unrestricted classification.
* [V](https://github.com/ProjectDXAI/math/tree/fb8786da5117799d90b64585afa036b58f1a3552/papers/05_amnesic_orchestration): deterministic minimal handoffs, invariant executable checks, separate fresh-context and context-preserving workers, and independent kernel gates. This directly addresses the current book formalization project's restarts. Its reported telemetry is observational and not independently replicated here.

## Exact tensor-moment corollary for determination

Let u_i=(-1)^(popcount(i)), i=0,...,2^k-1. For arbitrary d ≥ 1 take complementary binary d-way arrays A=(1+u^⊗d)/2, B=(1-u^⊗d)/2. Their difference moment for multi-index alpha is
`M_alpha(A-B)=product_j sum_i u_i i^(alpha_j)`.
The exponential generating function of the one-dimensional signed moments is `product_{r=0}^{k-1}(1-exp(2^r t))`. Therefore all moments of total degree less than dk vanish, and the moment at (k,...,k) equals `[(-1)^k 2^(k(k-1)/2) k!]^d`. Thus no polynomial measurement of total degree below dk distinguishes the two disjoint supports; a single mixed degree-dk monomial does. Coordinate marginal sums also agree. This is an elementary tensorization of classical Prouhet and DXRG's matrix construction, not a global novelty claim. It gives an explicit rank-one collision witness for observation filtrations, and connects conceptually to the finite recovery/proof-cost program.

`check_finite.py` independently checked 44,898 exact mixed-moment cases (k=1..10, d=1..4, each exponent 0..k) as well as the capacity and conjugacy arithmetic. These are separate evidence from a kernel replay and do not prove the big external results. No copyrighted upstream papers are redistributed.

## Independent checker status at archive staging

First local run of official bundled Lean 4.36.0 `con-ron --verified --jobs=1` timed out at 240 seconds (exit 124, no rejection and no pass); log retained. A four-job verified retry is running. DXRG reported its own successful con-ron and con-leche replays in Paper XLV, separately from our status. The dependency scan succeeded independently of the checker verdict. The exact exported root record and its type-expression constant resolve to name 749474 (`RiemannHypothesis`) with no arguments, matching the upstream source; the upstream's printed unfolded definition is separately supplied as the release asset `rh.definition.txt`.
