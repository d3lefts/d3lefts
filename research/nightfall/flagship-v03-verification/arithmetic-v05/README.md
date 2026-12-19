# NIGHTFALL flagship v0.5 — polynomial signature bridge (verification candidate)
2026-12-19. This is a new downstream integration candidate, not yet a replay receipt.

## Objective
Connect the exact finite trace realization theorem to monomial ratio systems and the eventual-periodicity endpoint. Source v0.4: NIGHTFALL_Flagship_v0.4_certified_arithmetic_realization.zip, SHA256 9162bfc4dccefaf7f0c205b9e725eb1aa9dcbcc446aa2dbbbf3f9a768e40aa34; its supplied log reports 25 audited declarations, standard axioms only, and false certificate rejection. Its complete source manifest passed verification here. No independent fresh local Lean replay is possible in this shell (no Lean toolchain installed).

## Mathematical bridge
Fix the nonzero coordinates of a candidate collision pair. Restrict all surviving monomials to that support. Their values are units. The ratio of two monomials with exponent vectors a,b is the Laurent row with integer exponent vector a-b. For a candidate torsion partition, require a ratio to equal the supplied torsion phase within each block. For every pair of distinct block representatives require the ratio to differ from every member of the complete finite torsion list. Treat off-diagonal coordinates by splitting into a finite disjunction: exactly one active is automatic, both inactive is impossible, both active require the coordinate monomial ratio != 1. Thus every such case is exactly an instance of the certified arithmetic realization theorem, given the checked diagonal certificate and power basis. The all-zero and empty monomial cases are included in support splitting.

Polynomial equality rows for F(x^n)-F(y^n) then evaluate via the grouped coefficient rows. Once the imported noncancellation result establishes grouping equivalence uniformly beyond a common threshold N, each row depends only on n mod q for a common torsion exponent q. Iterate the finite support/partition/phase signatures and off-diagonal cases, retain only feasible ones using the trace decision. For each residue r, mark it bad exactly if some feasible label has every grouped coefficient zero and satisfies off-diagonality. The complement gives the injective residues. A feasible bad label has an actual preimage collision; no assertion of a small threshold, efficient enumeration, or proof of general certificate completeness follows.

## Formal source and boundaries
- unitLaurent_monomialDifference: monomial ratios are exact Laurent rows.
- monomial_ratio_system_iff_laurent: equivalence of the original ratio system and Laurent feasibility.
- certified_monomial_signature_decision: direct composition with v0.4's original-RHS decision theorem.
- injective_iff_feasible_residue, collision_of_feasible_residue, eventual_injectivity_residue: finite feasibility/collision criterion and eventual-periodicity consequences under explicit label coverage, realization and factorization hypotheses.
- The existing SupportAssembly endpoint handles zero support. The full construction of signature labels and the proof instantiating uniform factorization for arbitrary polynomials are still to be encoded; they are not hidden behind a claim of full certification.
- The external RH/noncancellation dependency build succeeded previously (19,559 jobs), but composed replay failed on a tactic; its revised run 50454484962 is still in progress at the time of staging. RH is not a premise of the arithmetic decision theorem.
- No new novelty or independent review claim. Credit the earlier external theorem authors and all NIGHTFALL contributors. No merge/paper publication.

## Test
Run lean/replay.sh against pinned Mathlib 4.37 with its official cache and CACHE_TARGETS. The replay preserves the v0.4 negative integer certificate control and requires the new bridge endpoints in the axiom report. Until the workflow passes, the new source is provisional.
