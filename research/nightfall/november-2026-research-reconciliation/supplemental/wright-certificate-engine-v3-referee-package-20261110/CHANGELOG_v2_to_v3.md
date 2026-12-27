# Wright Certificate Engine: v2 → v3.0 referee revision

**Date:** 2026-11-10. **Author:** Devin J. Wright, NIGHTFALL Constellation. **Status:** Technical referee draft; not externally certified or accepted for publication.

## Direct repairs

1. **False quantifier removed.** V2 Theorem 1.8(c) incorrectly suggested every degree-`d` Boolean function requires at least `2^d-1` nonadaptive observations. In v3 the quantity `J_d` is the maximum, across all degree-at-most-`d` Boolean functions, of the minimum exact fixed determining-set size. The paper uses the known Chiarelli–Hatami–Saks lower construction `3·2^(d-1)-2` and Wellens upper bound `4.394·2^d`; AND of `d` bits is the counterexample to the old statement.
2. **Adaptive scope strengthened with proof.** Rather than continuing to claim an unproved infinite-product greedy policy, v3 adds Theorem 9.x: measurable finite-query prediction on an arbitrary independent product (possibly uncountably many coordinates), using finite-cylinder conditional expectations and a finite coarsened greedy tree. Query depth is bounded by `ceil(5·2^(3/2)·d^7 / (3·c_prod·eta^(3/2)))`. The bound for finite alphabets remains `ceil(5d^7/(3c_prod eta^(3/2)))`. The arbitrary-product tree is existential, not an exact greedy argmax over an arbitrary index set.
3. **No false exponent promotion.** Theorem 1.7 is a lower bound on crossing probability of order `V^2/d^4`. It does NOT establish the squared-resampling-influence inequality with exponents `(2,4)`. The jump-size gap remains explicitly open.
4. **Read-once pointer prior art credited.** Exponential nonadaptive variable relevance on fair-bit trees is not new. CHS (2020) supplied a stronger worst-case relevant-variable construction. The variance calculation is presented separately.
5. **Novelty moderated.** Localization on uniform cube is described as a candidate new refinement pending source-to-source comparison with earlier certificate/revealment methods, not a priority fact.
6. **Provenance and execution separated.** V2 historical code reports are not misrepresented as newly independently replayed. One large `audit2.py` run did not complete in this v3 session. The v3 finite runs and limits appear in manuscript and verifier outputs.

## Mathematical extensions integrated from parallel instances

7. **Exact interaction activation (Proposition).** ANOVA identity `E F(S_p)=Σ_T p^|T| ||f_T||_2^2` and incremental set gain `F(S∪{i})-F(S)=Σ_{T∋i,T\{i}⊂S} ||f_T||_2^2`; established theory, not claimed new.
8. **Sharp degree one (Theorem).** `max_i I_i(f)≥Var(f)^2` for bounded degree-one functions on arbitrary products, with exact extremizers `n^-1 Σ_i X_i` on fair signs. Self-contained proof.
9. **Stability under controlled dependence (Proposition).** If `a≤rho/nu≤b` against a product reference, derived localized inequalities with factor `b^(3/2)/a` and degree-`d` influence factor `a^2/b^(7/2)`. Requires the product-space certificate theorem as an imported dependency.
10. **Quantum prediction under upper density (Corollary).** If `rho≤B nu`, a product-law whole-symbol query predictor transfers with factor `B^(3/2)` in the query bound. No dependent-law coordinate influence assertion.
11. **Projected certificate-overlap sampling preserved.** The strong original-profile localization remains open; the proven relative statement uses the filtered projection `h`.

## Parallel claims not promoted to final theorems

- **General squared-influence exponent `(2,4)`:** open. A crossing probability bound cannot be converted without jump-size control.
- **Monotone `d^-5` variant, two-valued `V/d^3`, q-palette exact recovery, and special quantum-query improvements:** parallel drafts reported these; complete sourced proof dependencies and originality review were not in the supplied v2 or audit packet. They were not silently inserted or advertised as certified new theorems.
- **Full source-to-source novelty for localized weights:** not completed. Priority at the level of an exact inequality must be checked against Turturean, OSSS and earlier fractional-certificate literature.
- **Lean kernel certification:** the named compiled product-space sublemmas in parallel work are not a kernel proof of every new v3 statement. No blanket Lean certification is asserted.

## Certification and review status

- Finite examples were checked, with `v3_extensions_output.json` and `independent_audit_output.txt` supplied. These are counterexample searches or exact algebraic tests, not general proof certificates.
- The manuscript derives the new theorems with written arguments, conditional where explicitly stated on imported results.
- An independent nonauthor mathematician has not reviewed the full proof chain. V3 is intended for adversarial peer review, not for unqualified global priority or publication clearance.
