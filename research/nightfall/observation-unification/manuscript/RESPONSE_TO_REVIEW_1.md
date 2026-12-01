# Response to review 1 (Gemini), 1 December 2026

Manuscript: *Certificates and information: two source-defined measures of classical observation cost under correlated inputs*.

## Major issues

**1. Transfer mechanisms do not fit Definition 3.2. Accepted.**
* Added rule (T) Transfer: a reference source ρ, parameters (ε′, δ′), a certificate for ρ, and a transfer condition over all targets and all shallow trees. Theorem 3.3 is extended to cover it.
* Table 1 is split into leaf mechanisms (rule L) and transfer relations (rule T).
* A sentence now explains how mean-square transfers induce transfer conditions.
* The Simon (Thm 5.2) and slice (Thm 5.5) proofs now state their certificate explicitly:
  * Simon: R → P → T(injective labels) → product leaf.
  * Slices: T(access coupling) → product leaf, or the full-query leaf.

**2. Dependence on unreviewed notes. Partly accepted, and clarified.**
* **Product-mechanism depth and fractional-certificate rows.** These are not unreviewed notes. They are kernel-checked Lean theorems: `Nightfall.ProductSpace.Simulation.simulation_degree`, with `product_row_bound` in its import closure, PR #858, pinned run 44433153026. Table 1 and the proof of Theorem 5.5 now say so and credit the fractional-certificate method to Turturean.
* **Injective-label bound.** This one does rest on an unreviewed note. The statement and Table 1 still say so, and the Simon upper bound depends on it.
* **Future work.** A self-contained proof of the row bound in the paper would remove the dependence on Lean for readers. That is not yet done.

**3. Parameter mismatch between Theorem 5.4 and Lemma 4.4. Accepted.**
Lemma 4.4 now has a second form for exactly realizable Boolean classes with ε < 1/2 and δ ≤ 1/4, using direct rounding. The proof of Theorem 5.4 states the rounding step and cites that form.

## Minor issues

* **Degree of (f−t)² in Theorem 5.2. Not accepted.**
  * Leaf indicators of a decision tree are disjoint idempotents, so t² = Σ_ℓ c_ℓ² 1_ℓ has degree at most q₀, not 2q₀.
  * Hence K = max(2d, d+q₀) is correct. This is the observation behind the marginal-shadow mechanism.
  * The proof now spells this out.
* **Alphabet size A for odd n. Accepted.** The bound now reads A ≥ N + 1 − (3/√2)√N ≥ N/2 for N ≥ 16.
* **Lemma 4.4 when α = 1. Accepted.** The lemma assumes α ≥ 2 and notes that the α = 1 case is vacuous.
* **Oracle on general alphabets (Definition 2.1). Accepted.** The oracle is |i, b⟩ ↦ |i, b + x_i mod |A_i|⟩, with the indicator-degree argument for 𝒬_T ⊆ ℱ_{2T}.
* **Rule (P) changes the target class. Accepted.** Leaf mechanisms now range over target classes.
* **Table 2, product row.** κ_info changed from "≥ 0" to "—".
* **Reference [11].** Completed: Grillo and Marquezino, *Quantum Inf. Process.* **18** (2019), 99.
* **Trees.** Trees now output values in [0,1] by definition; clipping never increases error.
