import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-!
# Even-budget defects (any linearly ordered field) have no probabilistic realization (RCPP Theorem 3.1′ (b))

Moments are tested against even powers of linear forms. If a finitely supported measure
`Σ a_p δ_{x_p}` with every `x_p` in the possibility space `D` (signs of `a` arbitrary) and a
*positive* finitely supported measure `Σ b_q δ_{w_q}` have the same moments `φ ↦ Σ (φ ·)^{2j}`,
then every charged point `w_q` lies in `D`. If no nonzero point of the corruption locus lies
in `D` (no collision), the positive measure has zero even moments: an even-budget defect is
never shared by a probability law on the corruption locus.
-/

open Finset

namespace Nightfall.RCPP

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Positive mass on the corruption side is confined to `D`. -/
theorem even_moment_support {ι κ : Type*} (s : Finset ι) (t : Finset κ) (x : ι → V) (w : κ → V)
    (a : ι → K) (b : κ → K) (hb : ∀ q ∈ t, 0 ≤ b q) (D : Submodule K V)
    (hx : ∀ p ∈ s, x p ∈ D) {j : ℕ} (hj : 0 < j)
    (hmom : ∀ φ : Module.Dual K V,
      ∑ p ∈ s, a p * (φ (x p)) ^ (2 * j) = ∑ q ∈ t, b q * (φ (w q)) ^ (2 * j)) :
    ∀ q ∈ t, 0 < b q → w q ∈ D := by
  intro q hq hbq
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  have hleft : ∑ p ∈ s, a p * (φ (x p)) ^ (2 * j) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have : φ (x p) = 0 := (Submodule.mem_dualAnnihilator φ).mp hφ _ (hx p hp)
    rw [this, zero_pow (by omega), mul_zero]
  have hnn : ∀ q ∈ t, 0 ≤ b q * (φ (w q)) ^ (2 * j) := fun q hq =>
    mul_nonneg (hb q hq) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
  have hsum : ∑ q ∈ t, b q * (φ (w q)) ^ (2 * j) = 0 := by rw [← hmom φ, hleft]
  have hterm := (sum_eq_zero_iff_of_nonneg hnn).mp hsum q hq
  rcases mul_eq_zero.mp hterm with h | h
  · exact absurd h (ne_of_gt hbq)
  · exact pow_eq_zero_iff (by omega) |>.mp h

/-- **Even-budget non-realization.** With no collision (`w q ∈ D → w q = 0`), the positive
measure's even moments all vanish, so the common moment is zero. -/
theorem even_moment_vanishes {ι κ : Type*} (s : Finset ι) (t : Finset κ) (x : ι → V) (w : κ → V)
    (a : ι → K) (b : κ → K) (hb : ∀ q ∈ t, 0 ≤ b q) (D : Submodule K V)
    (hx : ∀ p ∈ s, x p ∈ D) (hcoll : ∀ q ∈ t, w q ∈ D → w q = 0) {j : ℕ} (hj : 0 < j)
    (hmom : ∀ φ : Module.Dual K V,
      ∑ p ∈ s, a p * (φ (x p)) ^ (2 * j) = ∑ q ∈ t, b q * (φ (w q)) ^ (2 * j)) :
    ∀ φ : Module.Dual K V, ∑ q ∈ t, b q * (φ (w q)) ^ (2 * j) = 0 := by
  intro φ
  refine sum_eq_zero fun q hq => ?_
  rcases (hb q hq).lt_or_eq with hpos | hzero
  · rw [hcoll q hq (even_moment_support s t x w a b hb D hx hj hmom q hq hpos), map_zero,
      zero_pow (by omega), mul_zero]
  · rw [← hzero, zero_mul]

end Nightfall.RCPP
