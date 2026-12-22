# Recoverability verification ledger — 22 December 2026

This is a source-and-replay ledger, not a statement that every numbered
result in the manuscript has been formalized. CI outcomes are associated
with immutable commits; consult the Actions runs for the live result of
the latest revision.

## Completed immutable verification receipts

| Commit | Actions run | Observed check |
|---|---:|---|
| `98ab15a7fe6f4e3ef4d2f6da4b6ecf000fcf0c97` | 51124757244 | 95 core axiom audits, complete pinned external dependency closure, 45 EFSC modules, general arithmetic parameter extraction |
| `3afaa6c164261d359bed4528e18e32728b58508a` | 51127068515 | 113 core audits including signed Laurent real-to-rational witnesses |
| `013f8dd92c05f5604ad9910052743410b26f3e77` | 51128151103 | 123 core audits including normalized two-half Gram reduction |
| `c1ef2b62c6134414b1718f42578d741c1a66741a` | 51129547229; 51129826143 | 130 core audits including exact product/split regions; independent cached full CI replay of this exact commit and general arithmetic extraction |
| `f7cc57a882b61e59581ae2ead52bb562cd62489d` | 51131813054 | 146 core audits plus complete EFSC replay and real-embedded signed arithmetic extraction |
| `a95e355285ac6eb6655621c585468ae71a3328f3` | 51132870240 | 153 core audits, 800 Lean reconstruction certificate checks and full EFSC replay |
| `2af1107f1aa897d2018b8e928890120e94089715` | 51135299838 | 176 core audits, 800 kernel certificate checks and all catalogue controls (core-only) |

In each listed core run, the negative-control proof was rejected. Only
the standard logical axioms `propext`, `Classical.choice`, `Quot.sound`
were permitted.

## Scope of the latest source

| Manuscript result(s) | Exact Lean scope | Remaining obligation |
|---|---|---|
| 1, 9–13 | General EFSC parameter extraction (pinned prior arithmetic proof); real-embedded signed root transport; rational witness on every feasible support; finite sign/direction decision; finite kernel certificate soundness/completeness; certified enumeration of all signed labels and all supports; three-valued checked decision; explicit univariate grid/noninjectivity example and higher-dimensional torus obstruction | Concrete executable number-field representation and automatic end-to-end preprocessing; verify latest checked arithmetic endpoint via current full CI |
| 3–5 | Hyperbola nonclosed locus; interpolation and algebraic edit lifts; retention and Singleton bound; two-chain separation | Real radical implementation; physical encoder realizing both chains |
| 44 (static width) | Exact finite noncoverage, component refinement, accepting-leaf label, matching rank lower/upper bounds on width and exact padded-clause width characterization | Local cohomological dimension and adaptive lower bound |
| 6–8, 45–51 | Comparability/order transport; exact polynomial threshold scan, nonconstant-output lower bound and affine parabola obstruction; finite evaluation restrictions | General affine-query local cohomology bounds, Ferrers composition, analytic monodromy and physical simultaneous attainment |
| 17–19 | Cross and discarded matrices; diagonal trace duality; normalized unit Gram rows, connectivity reduction, exact coherence disc parametrization and disc-or-point fiber | Arbitrary CPTP decoder optimality; reduction of arbitrary competing density matrices via positivity, code checks and Pauli/Walsh reconstruction |
| 27, 29, 35–36 | Sorted products exactly characterize the normalized log-concave numerical profiles; sharp powered pair region; optimal budget suffix; exact independent and singleton/pair numerical triple regions | Tensor trace-norm factorization and proof of local support optima |
| 32, 37 | Full complex sign-table existence lemmas including endpoints, strict coupled numerical witness, above-split boundary argument without a subsequence | Physical mixed conditional norm bound, optimality over all site allocations |
| 34 | Exact numerical maximum and limit of one half, via Young’s inequality and log asymptotics | Physical optimality and attainability hypotheses from 29/33 |
| 14–16, 20–26, 28, 30–31, 33, 38–43 | Supporting scalar phase, matrix and profile lemmas | Full binary support geometry, exact recovery profiles, generic failure and arc spectra |

## Reproduction and negative controls

- `bash audit_ci.sh` under Lean 4.36 and the Mathlib SHA pinned in the workflow.
- The expected axiom list is parsed directly from `Audit.lean`, and the
  audit fails if a declaration is absent or depends on an unapproved axiom.
- The false scalar-injectivity statement is deliberately rejected.
- `check_admissibility.py --emit-lean KernelExamples.lean` constructs 800
  exact rational kernel certificates with row transformations. 
- `lake env lean KernelExamples.lean` evaluates the generated exact
  matrix checks in Lean, including a deliberately incomplete kernel list.
- `bash audit_arithmetic.sh "$ABC" "$EFSC"` checks both external dependency
  revisions and rebuilds the 45-module EFSC chain before the arithmetic
  extraction theorem audit.

- `lake env lean CatalogueExamples.lean` tests accepted positive, accepted negative, and invalid certificate outcomes.

A valid finite matrix certificate proves kernel coverage, not just that
the listed vectors lie in the kernel. The untrusted RREF generator may
be replaced by any program producing the same type of checked witness.
This is author-side mechanized verification; no independent human
referee or global novelty clearance is inferred from CI.
