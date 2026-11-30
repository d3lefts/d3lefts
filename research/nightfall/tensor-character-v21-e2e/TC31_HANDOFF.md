# Tensor Character v3.1 — development handoff (2026-11-30)

Manuscript: NIGHTFALL_Tensor_Character_v3.1.pdf
SHA-256: 3cf21ea7190fcb0fe5bad2b371472aae8f105559ba42a49bd71671b4421beaa5

Branch: nightfall/tc31-dev, forked from nightfall/tc21-dev. Reuse its pinned Lean/mathlib environment, not a second local installation. No workflow, compiler, old receipt, or v2.1 source was intentionally changed. New declarations have NOT been elaborated or kernel-checked.

## Source map

- NullityProjection.lean: retained-subset triangular coefficient operator, filtration descent, degree and code preservation, primitive fixed points, idempotence (abstract nullity hypotheses), norm iteration.
- TC31Kernel.lean: concrete binary supported kernels, subset/kernel bijections, kernel cardinality, strict nullity descent, actual primitive output and idempotence.
- TC31Chebyshev.lean: radial polynomial degree/evaluation, bounded multilinear extension, Chebyshev off-cube estimate and norm product.
- TC31Average.lean: character average identities, concrete stage action and norm iteration.
- TC31Risk.lean: generalized source-risk composition (projection hypotheses explicit).
- TC31Terminal.lean: instantiate projection hypotheses from actual construction; source-risk and distribution-shift endpoints.
- TC31SharpFiber.lean: finite counting terminal with reference-pattern cover hypothesis explicit.
- TC31Main.lean: single development import target plus axiom-print checks.
- AnchoredCircuit.lean (inherited): reference-anchored locality, actual_anchored_circuit_sites. Inherited quantum, robust Wyner and tensor-code modules are imports, not proof of v3.1 coverage.

## Remaining exact-statement obligations

1. Elaborate every new file under the inherited pinned environment and fix all errors. No new success receipt exists.
2. Match the supported-kernel dimension to manuscript |S|-rank(S); complete convex coefficient/support assertion and small-degree identity improvement, and degree-only asymptotic norm estimate.
3. Discharge the cover premise of sharp_cover_count from actual disjoint circuit decomposition and anchored locality. Encode reference partition with a dummy unused-row marker; prove number of patterns at most Bell(d+1). Treat zero frequency and empty fibers. Compose to exact all-degree tensor fiber upper bound and its polynomial-in-L bound.
4. Formalize actual splitting construction on chosen sites, independence, unchanged sum, distinguishability of chosen site sets, and matching binomial lower bound.
5. Compose actual_general_risk with sharp bound and existing quantum acceptance representation, including epsilon/delta via squared-risk Markov and zero-degree/zero-query cases. Discharge exact query exponent and shift corollaries.
6. Match unchanged robust Wyner and tensor-code statements against v3.1; reuse only verified declaration/statement receipts, not blanket status. No v3.1 end-to-end claim until exact manuscript inventory closes.

## Replay gate

Development target: project/TC31Main.lean. Use existing source-only pinned GitHub replay environment and inherited dependency order. First elaborate the new import closure; retain logs. Then fill missing obligations and extend the endpoint import/audit list to cover every manuscript theorem and corollary. Audit forbidden placeholders and axiom dependencies using the existing policy. Do not treat a successful development import or a conditional counting terminal as manuscript certification. Do not dispatch a purported complete v3.1 certification until the missing obligations are discharged.

All new source is author-side candidate Lean. No new independent review, no compiler run, no certification promotion. The manuscript is unchanged.
