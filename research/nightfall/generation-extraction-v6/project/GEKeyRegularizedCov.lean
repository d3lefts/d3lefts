import GEKeyGramTest

namespace Nightfall.GEv6.FullRank
open scoped ComplexOrder
noncomputable section

/-- Exact uniform bound for the between-component terms of a regularized
covariance. This constant stays below one even when the original state has
a nontrivial null space. -/
theorem regularized_shift_component (d t w v Δ : ℝ)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hw : 0 ≤ w) (h1 : w ≤ 1)
    (hv : 0 ≤ v) (hΔ : Δ ^ 2 ≤ d*v) :
    t*w*Δ^2 ≤ (d/(1+d)) * (t*v + t*w*Δ^2) := by
  have hden : 0 < 1+d := by linarith
  have hq : w*Δ^2 ≤ d*v := calc
    _ ≤ 1*Δ^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg Δ)
    _ = Δ^2 := one_mul _
    _ ≤ _ := hΔ
  have hqw := mul_le_mul_of_nonneg_left hq ht
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  nlinarith only [hqw]

/-- Two covariance components, each with its own variance budget, combine
with their maximum contraction constant. -/
theorem covariance_two_component_bound (z w : ℂ)
    (a b c d μ ν : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hm : 0 ≤ μ) (hn : 0 ≤ ν)
    (hz : ‖z‖ ≤ μ * Real.sqrt a * Real.sqrt c)
    (hw : ‖w‖ ≤ ν * Real.sqrt b * Real.sqrt d) :
    ‖z+w‖ ≤ max μ ν * Real.sqrt (a+b) * Real.sqrt (c+d) := by
  let r := max μ ν
  have h0 : 0 ≤ r := hm.trans (le_max_left _ _)
  have hz' : ‖z‖ ≤ r * Real.sqrt a * Real.sqrt c :=
    hz.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
  have hw' : ‖w‖ ≤ r * Real.sqrt b * Real.sqrt d :=
    hw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
  have hcs : Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d ≤
      Real.sqrt (a+b) * Real.sqrt (c+d) := by
    have h₁ : 0 ≤ Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d := by positivity
    have h₂ : 0 ≤ Real.sqrt (a+b) * Real.sqrt (c+d) := by positivity
    have hsq : (Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d)^2 ≤
        (Real.sqrt (a+b) * Real.sqrt (c+d))^2 := by
      rw [mul_pow, Real.sq_sqrt (add_nonneg ha hb), Real.sq_sqrt (add_nonneg hc hd)]
      have e : (Real.sqrt a * Real.sqrt d - Real.sqrt b * Real.sqrt c)^2 =
          a*d + b*c - 2*(Real.sqrt a * Real.sqrt c)*(Real.sqrt b * Real.sqrt d) := by
        calc
          _ = (Real.sqrt a)^2*(Real.sqrt d)^2 + (Real.sqrt b)^2*(Real.sqrt c)^2 -
            2*(Real.sqrt a * Real.sqrt c)*(Real.sqrt b * Real.sqrt d) := by ring
          _ = _ := by rw [Real.sq_sqrt ha, Real.sq_sqrt hd, Real.sq_sqrt hb, Real.sq_sqrt hc]
      have hh : (Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d)^2 =
          a*c + b*d + 2*(Real.sqrt a * Real.sqrt c)*(Real.sqrt b * Real.sqrt d) := by
        calc
          _ = (Real.sqrt a)^2*(Real.sqrt c)^2 + (Real.sqrt b)^2*(Real.sqrt d)^2 +
            2*(Real.sqrt a * Real.sqrt c)*(Real.sqrt b * Real.sqrt d) := by ring
          _ = _ := by rw [Real.sq_sqrt ha, Real.sq_sqrt hc, Real.sq_sqrt hb, Real.sq_sqrt hd]
      rw [hh]
      have he := sq_nonneg (Real.sqrt a * Real.sqrt d - Real.sqrt b * Real.sqrt c)
      rw [e] at he
      nlinarith only [he]
    exact (sq_le_sq₀ h₁ h₂).mp hsq
  calc
    ‖z+w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le _ _
    _ ≤ r * Real.sqrt a * Real.sqrt c + r * Real.sqrt b * Real.sqrt d := add_le_add hz' hw'
    _ = r * (Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d) := by ring
    _ ≤ r * (Real.sqrt (a+b) * Real.sqrt (c+d)) := mul_le_mul_of_nonneg_left hcs h0
    _ = _ := by ring
end
end Nightfall.GEv6.FullRank
