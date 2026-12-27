# Research log 19 · Results and limits

> Historical record for edition 19.0. See Revision_19_1.md for the updated article, layouts and verification scope.

## What changed on 26 December 2026

The finite example led to a more general question during the calculation. Instead of restricting competitors to dephased states, Study 00 allows every physical state, every collection of local regions and every target in the real span of the commuting X translations of a binary linear code. The symmetry of the target leaves one basic challenge. A classical law may fit the reported Pauli averages yet fail other local matrix tests. The coset proof constructs a state for each character law and attains all local total variations as trace distances, including for overlapping regions. This proves the reverse direction needed to use a classical pair as a quantum lower bound.

The nine-site example sharpens a determination threshold to an error profile. Its strongest simple test occurs at a = 1/9. The two extreme t values are −1/3 and 5/9. For error in the reported density matrices, compare full local distances against twice the allowance. The original plan was to test exact records. The bounded-error extension and the binary-code reduction were added after the initial design.

## Verification routes

* The written upper bound averages projectors on subsystems of sizes seven and eight. The lower bound constructs a pair of density matrices that admit the same local midpoint reports.
* The rational implementation starts with parity checks on all 512 bit strings, computes all local character signatures, builds the difference body, and eliminates a coordinate by combining supporting inequalities. Its computed envelope is compared to each formula including each bend. Direct partial traces and rational Schur complements test endpoints separately. Moving by 1/10,000 outside either endpoint fails positivity in all six test pairs. All 512 ambient X eigenvectors also pass the projector identities.
* Eight real-variable Lean lemmas check interval inequalities, a pointwise lower bound, bias and estimator bounds, the witness segment and distance inequalities. Inputs to those lemmas include the spectrum inequalities. They do not formalize the measurement or coset reduction.
* The Python and Lean code was developed alongside the manuscript with AI assistance. The cross-checks use different computations. Neither the program author nor its computational tools constitute independent non-author peer review.
* The HTML arithmetic was tested offline both against a small DOM model and in headless Chromium, using all slider grid positions. The exhibit displays rounded coordinates but exact rational interval and error labels on those grids.

## Closest external methods checked for the new note

Two relevant external references were checked at the level of their bibliographic records and abstracts. [Ettehad and Foucart, 2020](https://arxiv.org/abs/2004.00192) place bounded observation errors and construction of recovery maps in classical optimal recovery. [Aloy, Fadel and Tura, 2020](https://arxiv.org/abs/2001.04440) use symmetry and semidefinite programming for marginals under a symmetric-state promise. The present construction uses neither an a priori promise of permutation symmetry nor measured Pauli averages in place of entire marginal matrices. Finite linear programming duality, character orthogonality, Pauli observables and trace-distance contractivity are established methods. The specific simultaneous-distance realization and closed error profile are the proposed contributions for specialist comparison. No global priority conclusion follows from this targeted check. Earlier priority notes retain their own dates and scopes.

## Reproducibility record

* The archived dossier and its standalone upload differ in PDF bytes, with matching normalized text on all ten pages. The six uploaded source ZIP files are retained exactly. The v18 source matches the earlier working release byte for byte. Its own two nested PDFs rebuilt identically. The separately supplied versions in the papers folder are text-equivalent, with different PDF hashes.
* The structural and calculus proofs used Lean 4.36.0 with the matching cached Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The supplied audit roots were compiled from source in dependency order. The two inventories report 253 and 300 names. All 39 negative files were rejected, some by elaboration. Rejecting these fixtures alone establishes no theorem. The archived classical inputs are retained as hypotheses where present.
* The v18 extended run initially stopped on import of CVXPY after the first three default programs. The other six programs were run from a fresh copy of the same source tree with CVXPY 1.10.0 available, using the default grid. The nine summary lines report 249 passes with zero failures in aggregate across the interrupted and resumed runs. The initial failure log is retained. The optional finer-grid and figure runs are outside this replay.
* The initial reader rebuild omitted the claim source table from its temporary directory. The build script now copies that table. A fresh rebuild passed the content checks and all three top-level PDFs reproduced byte for byte. The local browser launcher also lacked a browser binary. A separate Chromium 143.0.7499.0 executable ran the offline layout and arithmetic tests.
* The first compiler run on the new scalar lemmas requested noncomputable annotations on two real-valued definitions. The final checked file has the annotations and no admitted goals.

## Next decisive review

Re-derive the simultaneous trace-distance equality on a general linear code without using the square's symmetry. Check the local subgroup table for regions of sizes seven and eight. Then ask whether the same lower-bound construction works for noncommuting observables. No such extension is used here. For the physics study an independent functional analyst should review the partial-diagonal descent and the automatic continuity step separately.
