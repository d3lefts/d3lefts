import GEKeyCenteredTensorGram

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {U V : Type*} [Fintype U] [Fintype V]

def coordinateEnergy (x : U → ℂ) : ℝ := (star x ⬝ᵥ x).re

theorem coordinate_energy_nonnegative (x : U → ℂ) : 0 ≤ coordinateEnergy x :=
  (RCLike.nonneg_iff.mp (dotProduct_star_self_nonneg x)).1

theorem coordinate_self_pair_norm (x : U → ℂ) :
    ‖star x ⬝ᵥ x‖ = coordinateEnergy x := by
  have hb := (RCLike.nonneg_iff.mp (dotProduct_star_self_nonneg x))
  rw [RCLike.im_eq_complex_im] at hb
  have he : star x ⬝ᵥ x = (coordinateEnergy x : ℂ) := by
    apply Complex.ext
    · simp [coordinateEnergy]
    · simpa using hb.2
  rw [he]
  simp [abs_of_nonneg (coordinate_energy_nonnegative x)]

theorem cross_mulVec_centered [DecidableEq V] (M : Matrix U V ℂ)
    (i0 : U) (j0 : V) (hrow : ∀ j, M i0 j = if j = j0 then 1 else 0)
    (y : V → ℂ) (hy : y j0 = 0) : (M *ᵥ y) i0 = 0 := by
  change (∑ j, M i0 j * y j) = 0
  simp [hrow, hy]

/-- Testing the cross pairing against its own output yields a centered
Gram bound. The proof does not assume an optimizer or an SVD. -/
theorem centered_cross_gram_from_covariance [DecidableEq V]
    (M : Matrix U V ℂ) (i0 : U) (j0 : V)
    (hrow : ∀ j, M i0 j = if j = j0 then 1 else 0)
    (μ : ℝ) (hμ : 0 ≤ μ)
    (hcap : ∀ (x : U → ℂ) (y : V → ℂ), x i0 = 0 → y j0 = 0 →
      ‖star x ⬝ᵥ (M *ᵥ y)‖ ≤
        μ * Real.sqrt (coordinateEnergy x) * Real.sqrt (coordinateEnergy y))
    (y : V → ℂ) (hy : y j0 = 0) :
    coordinateEnergy (M *ᵥ y) ≤ μ^2 * coordinateEnergy y := by
  let z := M *ᵥ y
  have hz : z i0 = 0 := cross_mulVec_centered M i0 j0 hrow y hy
  have h := hcap z y hz hy
  change ‖star z ⬝ᵥ z‖ ≤ _ at h
  rw [coordinate_self_pair_norm] at h
  let a := Real.sqrt (coordinateEnergy z)
  let b := Real.sqrt (coordinateEnergy y)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a^2 = coordinateEnergy z := Real.sq_sqrt (coordinate_energy_nonnegative z)
  have hb2 : b^2 = coordinateEnergy y := Real.sq_sqrt (coordinate_energy_nonnegative y)
  change coordinateEnergy z ≤ μ * a * b at h
  change coordinateEnergy z ≤ μ^2 * coordinateEnergy y
  rw [← ha2, ← hb2]
  by_cases haz : a = 0
  · simp [haz, mul_nonneg (sq_nonneg μ) (sq_nonneg b)]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
    have hlin : a ≤ μ*b := by
      apply (mul_le_mul_iff_right₀ hap).mp
      rw [← ha2] at h
      nlinarith
    calc
      a^2 ≤ (μ*b)^2 := pow_le_pow_left₀ ha hlin 2
      _ = μ^2 * b^2 := by ring
end
end Nightfall.GEv6.FullRank
