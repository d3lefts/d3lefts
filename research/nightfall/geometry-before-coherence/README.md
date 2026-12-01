# Geometry Before Coherence — v4.1

Author: Devin J. Wright  
Manuscript date: 30 November 2026  
Status: manuscript source preserved; initial Lean formalization candidates only.

## Canonical manuscript source

- `manuscript/Geometry_Before_Coherence_v4.1.tex` is the recovered v4.1 TeX source.
- `manuscript/Geometry_Before_Coherence_v4.1_SHA256SUMS.txt` records the supplied manuscript checksums.
- The matching v4.1 PDF is retained in the ChatGPT Library; the repository addition in this commit is the TeX source, not a regenerated PDF.

## Lean source

- `project/GBCFiniteCore.lean`: finite matrix marginals, support and restriction identities, entrywise dephasing and algebraic inverse candidates.
- `project/GBCModel.lean`: binary tensor-code, state, density, marginal, UDA, geometry and code-parameter definitions; several `claim...` declarations are proposition-valued targets, not proofs.
- `project/GBCMain.lean`: import root only.
- `.nightfall/units/gbc-v41-initial.json`: selects nine declarations from `GBCFiniteCore` for the initial source-only certification unit.

## Exact certification boundary

This branch is **not** a full-manuscript formalization and must not be described as certified.

The nine selected declarations are source-level proof candidates. They have not been elaborated or kernel-replayed in this work. The generic marginal identities have explicit support, distance and injectivity hypotheses; the manuscript-specific code instances that discharge those hypotheses are not yet proved here. The proposition-valued targets in `GBCModel.lean` do not establish their own truth.

Still outstanding for full coverage are, at minimum:

1. Source-exact identification of the evaluation rows with the tensor-code construction, including cardinality, minimum distance, intersection, information-set and maximum-weight lemmas.
2. Labeled geometry reconstruction and order-three minimality, including the Euclidean dimension argument.
3. Arbitrary-phase pure-state UDA at order `2^L`, the local phase-dependent parent Hamiltonian, exact gap-one proof and fidelity certificate.
4. Full-code-space mixed-state UDA and sharpness at order `2·3^(L-1)`, including positivity and the explicit perturbation witness.
5. Dephasing-channel correspondence, positive-definiteness for `0 ≤ λ < 1`, and the two endpoint determination transition.
6. Spectral-price comparison, local-linear restriction maps, strict positivity at the recovered placement, regrouping identities and the stated benchmark.
7. Finite-sample geometry recovery, exact original-bit query/Wyner results, and all substantive Appendix A claims.

No compiler, workflow, certification or receipt generation was run while preparing this repository handoff. The repository's pinned toolchain and existing CI configuration are left unchanged. Independent manuscript-to-declaration review and a named-axiom audit remain mandatory before any certification claim.

## PR

Initial source branch: `cert/geometry-before-coherence-v41`  
PR: https://github.com/d3lefts/d3lefts/pull/1313
