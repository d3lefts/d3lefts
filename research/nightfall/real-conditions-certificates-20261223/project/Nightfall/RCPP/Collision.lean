import Nightfall.BlockPacking

/-!
# Collision part of the restriction defect (RCPP Theorem 1.2 (1), Lemma 1.1 (a) inclusion)

For any polynomial encoding `φ`, any set `A` and any budget `r`, the obstruction ideal
`J_r(A) = Φ^* I(Z_r)` vanishes on the whole collision locus `N_r = Φ^{-1}(Z_r)`.
Consequently a polynomial that is nonzero at a collision point is never a certificate.
Over any field; no hypothesis on `φ`.
-/

open MvPolynomial Nightfall.Recoverability Nightfall.Composition Nightfall.Calculus

set_option linter.unusedSectionVars false

namespace Nightfall.RCPP

variable {K : Type*} [Field K] [DecidableEq K] {ι σ : Type*} [Fintype ι]

/-- The collision locus `N_r(A) = Φ^{-1}(E^{r-1}(Φ(A)))`. -/
noncomputable def collisionLocus (φ : ι → MvPolynomial σ K) (A : Set (σ → K)) (r : ℕ) : Set (σ → K) :=
  encode φ ⁻¹' editChain (encode φ '' A) r

/-- `J_r(A) ⊆ I(N_r(A))`. -/
theorem obstruction_le_vanishing_collision (φ : ι → MvPolynomial σ K) (A : Set (σ → K))
    (r : ℕ) : obstruction φ A r ≤ vanishingIdeal (collisionLocus φ A r) := by
  rw [obstruction, Ideal.map_le_iff_le_comap]
  intro F hF
  rw [Ideal.mem_comap, mem_vanishingIdeal]
  intro b hb
  rw [← eval_encode]
  exact (mem_vanishingIdeal _ _).mp hF _ hb

/-- **Collision obstruction.** A polynomial nonzero at a collision point is not in `J_r(A)`. -/
theorem not_mem_obstruction_of_collision (φ : ι → MvPolynomial σ K) (A : Set (σ → K))
    (r : ℕ) {b : σ → K} (hb : b ∈ collisionLocus φ A r) {g : MvPolynomial σ K}
    (hg : eval b g ≠ 0) : g ∉ obstruction φ A r := by
  intro h
  exact hg ((mem_vanishingIdeal _ _).mp (obstruction_le_vanishing_collision φ A r h) b hb)

/-- **Non-saturation from a collision.** If some `g ∈ I` is nonzero at a collision point,
then `I ⊄ J_r(A)`; with `I = I(A)^r` this is the collision part of the defect. -/
theorem not_le_obstruction_of_collision (φ : ι → MvPolynomial σ K) (A : Set (σ → K))
    (r : ℕ) {b : σ → K} (hb : b ∈ collisionLocus φ A r) {I : Ideal (MvPolynomial σ K)}
    {g : MvPolynomial σ K} (hgI : g ∈ I) (hg : eval b g ≠ 0) : ¬ I ≤ obstruction φ A r :=
  fun hle => not_mem_obstruction_of_collision φ A r hb hg (hle hgI)

/-- The collision locus contains `A` once the budget is positive. -/
theorem subset_collisionLocus (φ : ι → MvPolynomial σ K) (A : Set (σ → K)) {r : ℕ}
    (hr : 1 ≤ r) : A ⊆ collisionLocus φ A r := by
  intro a ha
  have h1 : encode φ a ∈ editChain (encode φ '' A) 1 :=
    ⟨encode φ a, ⟨a, ha, rfl⟩, by simp [hamming]⟩
  exact editChain_mono _ hr h1

end Nightfall.RCPP
