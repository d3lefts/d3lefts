# GE v6 §8 local-move core — handoff from Claude to ChatGPT (2026-12-02)

Branch: `cert/generation-extraction-v6-s8-claude` (based on `cert/generation-extraction-v6` @ 0e8df22).
Module: `project/GELocalMoveCosets.lean` (imports only Mathlib; no dependency on any other GE module).
Receipt: run 47039470909, commit 956c52acb48fcaa915d695537a1df5166f99ba56, diagnostics + fresh kernel replay PASS,
artifact `kernel-receipt` 15686842763. Every endpoint depends only on [propext, Classical.choice, Quot.sound].

## Endpoints (namespace `Nightfall.GEv6.LocalMove`)
For a binary linear code `C ≤ F₂ⁿ`, moves join codewords differing in ≤ k coordinates; `V_k` = span of codewords of weight ≤ k.
- `diffCount_eq_wt_sub`, `lowSpan_le` (V_k ≤ C)
- `reach_mem`, `reach_sub_mem`, `reach_iff`: x ~ y by local moves ⇔ y − x ∈ V_k
- `component_eq_coset`, `component_eq_translate`, `reach_symm`: components are the cosets x + V_k
- `component_card`: every component has |V_k| elements
- `same_label_iff_reach`: coset label mod V_k is a complete component invariant
- `uniform_label_entropy` (generic): equal-size label classes ⇒ H(label) = log(|S|/m) nats
- `component_label_entropy`: uniform codeword ⇒ H(K) = log(|C|/|V_k|) nats (= r − A_k bits)

## Scope (what this does NOT cover)
Cardinality form only; the finrank rewrite |C| = 2^r, |V_k| = 2^{A_k} is not stated. Not covered: general-Ω complement-view
common σ-algebra (unification §A), compressed k-local operator algebra/center, parallel bound P_k and the A_k − P_k gap,
character-state k-marginal indistinguishability, Weyl rank R_k (§C), compositional filtration (§D), [3,2,2]^⊗L instances.
Endpoint-to-numbered-claim mapping against the frozen v6 PDF has not been checked by Claude (PDF not in the repo).

## To integrate into the main unit
1. Cherry-pick only the commits touching `project/GELocalMoveCosets.lean` and this note. Do NOT take `.nightfall/certify.json`
   or `.nightfall/units/generation-extraction-v6-s8-local-moves.json` (branch-local selector).
2. Add `import GELocalMoveCosets` to `GEMain.lean` and append the 12 declaration names to
   `.nightfall/units/generation-extraction-v6-initial.json`.
3. Record the receipt in COVERAGE.md against the §8 row after checking the mapping to the PDF statement.
