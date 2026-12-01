# CSP v7.0 source checkpoint (2026-11-30)

Exact PDF SHA-256: db77937edcce5bbfd03ba78b394320d76571f5dd933134960c0ca30a867b8e68.
Status: **partial, unelaborated source candidates; not E2E-ready**.
Scope: v7.0, not v6. No local Lean or pin changes. Candidate statements file
is not an independently reviewed complete frozen inventory.

Implemented exact algebraic subclaims:
- 4.1 three-level homometric polynomial, distinct means, nonreflection; remaining normalization, two-level minimality, six-point witness and characteristic-function semantics.
- 7.2 cancellation and sharp per-reading error constants; analytic remainder/limit still needed.
- 8.2 null two-scale cancellation and finite error arithmetic; Jacobi determinant and correspondence limits still needed.
- 13.1 contraction arithmetic; full Riemann decomposition/trace not yet formalized.
- 13.3 rearrangement only (not the geometric proposition).
- 15.5 benchmark ratios; oscillator and area readout derivation needed.
- 15.6 exact scalar optimization; probabilistic bound and normalization needed.

Remaining numbered results:
2.2 quotient metric, 3.2 anchored response, 3.3 characteristic uniqueness/error/variance,
4.1 remaining as above, 5.1–5.2 conformal inverses, 6.1 curvature consistency,
7.1 incidence pseudoinverse minimax, 7.2 limits, 8.2–8.4 Ricci inverse/minimality/angular moments,
9.1,9.3–9.6 classical corner expansion and 20-probe inverse/minimality/stability,
10.2–10.3 VSC and off-shell countermodel, 11.1 tidal strength,
12.1–12.4 optical factorization/off-shell sixth order/Bel–Robinson/Petrov and 16-direction alternative,
13.1–13.4 angular, fixed-volume expansion and conditional Einstein chain,
14.1–14.2 covariance harmonics and probe identities,
15.1–15.6 oscillator covariance, variation, Gibbs benchmark, Weyl obstruction, units and resolution.
Section 16 is a conjecture; no theorem claim. Preserve assumptions of correspondence,
calibration, physical control, literature geometric expansions and finite-cutoff model.
Next decisive step: exact 20x20 inverse and 9/16 probe matrices, then kernel-run
only completed source after semantic review. No canonical replay selector until complete.

## Exact principal finite inverse checkpoint

Reconstructed the actual 20-probe matrix from the bivector basis and three Lorentz frames, then P M. Exact rational Gauss–Jordan confirmed both manuscript determinants and induced infinity norms: -1536/48828125, 155/4; -1171875/11672468669822098432, 217/2. Both left and right inverse products were checked exactly. The rational certificate and Lean finite inverse/norm candidates are now committed. Pending: Lean expression of the wedge-to-matrix construction (literal matrices currently bound by independent semantic check), determinant row-operation proof, real-linear inversion and minimality, and actual kernel elaboration. No certificate promotion.

## Geometry-linked inverse candidates

CurvatureGeometry.lean encodes the actual bivector basis, Bianchi constraint, Lorentz boosts, local direction schedule, null Ricci contraction and fourth-order corner coefficient. The candidate finite theorem matrix_from_geometry connects every literal matrix entry to those definitions; positive_map_formula similarly connects the positive mixing matrix. This removes the literal-matrix-only proof gap at the source level, subject to Lean elaboration and independent statement review. The determinant theorem and geometric/analytic hypotheses remain open.

## Determinant construction

Exact rational products pre*M = L*U verified for both matrices, with pre unit upper triangular, L unit lower triangular, and U upper triangular. Product of U diagonal equals the printed determinant in each case. CurvatureDeterminant.lean contains the actual matrix multiplication and triangular determinant proofs. This avoids factorial determinant evaluation. Candidate source only; no kernel run.

## Ricci and optical continuation

RicciOptics.lean gives the actual nine-direction trace-free Ricci data and inverse, inverse injectivity, sharp componentwise error bounds and attaining row signs; actual symmetric screen trace, determinant, Weyl strength, off-shell sixth-order coefficient identity and recovery; vacuum sixth-order cancellation/error; screen rotation strength invariance; and clock-corner fourth-order cancellation/error. These are mathematical proof source candidates, not a claim of an implemented smooth Lorentzian manifold, ODE Taylor, or sphere integration framework. Remaining: analytic and geometric bridges, general metric and covariance theorems, and explicit frozen complete endpoint map.

## Relative calibration — Theorem 7.1 (source checkpoint)

RelativeCalibration.lean (362 lines, no literal sorry/admit/axiom placeholders) is imported by Main.lean. It defines the signed incidence linear map on finite real Euclidean spaces, rooted component connectivity, component sums, and the actual zero-root submodule. It proves candidate statements for the kernel characterization, grounding preserving all edge measurements, injectivity on grounded potentials, positive definite reduced Laplacian, the reduced solve and recovery of the full adjoint equation. It also provides the minimum-norm edge solution, sharp upper bound and indistinguishable ± witnesses for arbitrary estimators (including the zero case), and unbounded error for a nonzero component sum. The IsLeast formulation is over all attainable uniform error bounds, not just linear estimators. The Moore–Penrose identification is proved for P satisfying BPB=B and (BP)*=BP; existence of the standard pseudoinverse itself and selection of a rooted component partition for an arbitrary unlabeled graph are not separately mechanized here. The graph theorem takes an explicit valid rooted partition; the result does not assume the grounded solve as a hypothesis. Source proof candidates only, no Lean elaboration or independent proof review. This replaces the earlier missing-7.1 entry with an implemented candidate pending those checks. No workflow dispatch, pin changes, or E2E claim.
