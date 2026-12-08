import GESlowLeakWynerCeiling

namespace Nightfall.GEv6
open Nightfall.Route1Polylog
noncomputable section

/-- An explicit degree polynomial bounds the reciprocal influence
threshold uniformly over tolerance and over all original alphabet sizes. -/
theorem slow_leak_gamma_reciprocal (d : ℕ) (τ : ℝ)
    (hτ : 0 < τ) (ht : τ ≤ 1) :
    1 / gam d τ ≤
      (Real.pi ^ 2 * ((d:ℝ)+1)^2)^3 / (Real.sqrt (3/12500) * τ^3) := by
  let D := Real.pi ^ 2 * ((d:ℝ)+1)^2
  let C := Real.sqrt (3/12500)
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hC2 : C^2 = 3/12500 := Real.sq_sqrt (by norm_num)
  have hG : 0 < gam d τ := gam_pos d τ hτ
  have hG2 : (gam d τ)^2 = 3*τ^5/(12500*D^6) := by
    unfold gam
    exact Real.sq_sqrt (by positivity)
  have hp : τ^6 ≤ τ^5 := by
    rw [show τ^6 = τ^5*τ by ring]
    simpa using mul_le_mul_of_nonneg_left ht (pow_nonneg hτ.le 5)
  have hz : 0 < C * τ^3 / D^3 := by positivity
  have hsq : (C*τ^3/D^3)^2 ≤ (gam d τ)^2 := by
    rw [hG2,div_pow,mul_pow,hC2]
    have hD6 : 0 < D^6 := pow_pos hD _
    have he : (D^3)^2 = D^6 := by ring
    rw [he]
    have hr : 3*τ^5/(12500*D^6) = (3/12500)*τ^5/D^6 := by ring
    rw [hr,show (τ^3)^2 = τ^6 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hD6.le
  have hlow : C*τ^3/D^3 ≤ gam d τ := by
    by_contra! hh
    have hx := mul_pos (sub_pos.mpr hh) (add_pos hz hG)
    nlinarith only [hx,hsq]
  rw [div_le_div_iff₀ hG (by positivity)]
  rw [one_mul, mul_comm ((Real.pi ^ 2 * ((d:ℝ)+1)^2)^3) (gam d τ)]
  change C * τ^3 ≤ gam d τ * D^3
  exact (div_le_iff₀ (pow_pos hD 3)).1 hlow

end
end Nightfall.GEv6
