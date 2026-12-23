import GSFactor
import GSSimplexSum

/-! The two families for which the stability constant has to grow. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

theorem factorSimplex : claimFactorSimplex := by
  intro r hr
  have hdim : Module.finrank (ZMod 2) (simplexSum 1 r) = r := by
    rw [finrank_simplexSum, one_mul]
  refine ⟨by rw [card_sites, one_mul], hdim, probOrder_simplexSum le_rfl hr, fun he c hc => ?_⟩
  have h := factor_needed (simplexSum_ne_bot le_rfl (by omega)) (by rw [hdim]; exact he)
    (by norm_num) hc
  rw [hdim] at h
  have e : (2 : ℝ) ^ 3 - 1 = 7 := by norm_num
  rw [e] at h
  exact h

theorem factorCopies : claimFactorCopies := by
  intro m hm
  have hdim : Module.finrank (ZMod 2) (simplexSum m 3) = 3 * m := by
    rw [finrank_simplexSum, mul_comm]
  refine ⟨by rw [card_sites]; omega, hdim, ?_, fun he c hc => ?_⟩
  · rw [probOrder_simplexSum (by omega) (by norm_num), max_eq_right hm]
  have h := factor_needed (simplexSum_ne_bot (by omega) (by norm_num))
    (by rw [hdim]; exact he.mul_left 3) (by omega) hc
  rw [hdim] at h
  refine le_trans ?_ h
  have h1 : (1 : ℝ) < 2 ^ m := one_lt_pow₀ (by norm_num) (by omega)
  have hq : 0 < Real.sqrt (2 ^ m - 1) := Real.sqrt_pos.mpr (by linarith)
  have hinv : 0 ≤ 1 - ((2 : ℝ) ^ (3 * m))⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have h2 : (2 : ℝ) ^ m * Real.sqrt (2 ^ m - 1) ≤ Real.sqrt (2 ^ (3 * m)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have h3 : (2 : ℝ) ^ (3 * m) = (2 ^ m) ^ 2 * 2 ^ m := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [le_div_iff₀ hq, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 hinv

end Nightfall.GeometryOfStatistics
