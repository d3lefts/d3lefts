import GEKeyRegularizedCov

namespace Nightfall.GEv6.FullRank
open scoped ComplexOrder
noncomputable section

/-- Weighted within-state and between-state covariances combine with a
single contraction, uniform in the positive smoothing parameter. -/
theorem regularized_covariance_uniform
    (t w d μ vx vy ux uy : ℝ) (z x y : ℂ)
    (ht : 0 ≤ t) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hd : 0 ≤ d) (hm : 0 ≤ μ)
    (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) (hux : 0 ≤ ux) (huy : 0 ≤ uy)
    (hx : ‖x‖^2 ≤ d*ux) (hy : ‖y‖^2 ≤ d*uy)
    (hz : ‖z‖ ≤ μ * Real.sqrt vx * Real.sqrt vy) :
    ‖(w : ℂ)*z + ((t*w : ℝ) : ℂ)*star x*y‖ ≤
      max μ (d/(1+d)) *
        Real.sqrt (w*vx + (t*ux + t*w*‖x‖^2)) *
        Real.sqrt (w*vy + (t*uy + t*w*‖y‖^2)) := by
  let ν := d/(1+d)
  have hn : 0 ≤ ν := by dsimp [ν]; positivity
  have htw : 0 ≤ t*w := mul_nonneg ht hw
  have hpx : 0 ≤ t*ux + t*w*‖x‖^2 := by positivity
  have hpy : 0 ≤ t*uy + t*w*‖y‖^2 := by positivity
  have hfirst : ‖(w : ℂ)*z‖ ≤ μ * Real.sqrt (w*vx) * Real.sqrt (w*vy) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw,
      Real.sqrt_mul hw, Real.sqrt_mul hw]
    calc
      w * ‖z‖ ≤ w * (μ * Real.sqrt vx * Real.sqrt vy) :=
        mul_le_mul_of_nonneg_left hz hw
      _ = _ := by
        linear_combination (μ * Real.sqrt vx * Real.sqrt vy) * (Real.sq_sqrt hw).symm
  have hsecond : ‖((t*w : ℝ) : ℂ)*star x*y‖ ≤
      ν * Real.sqrt (t*ux+t*w*‖x‖^2) * Real.sqrt (t*uy+t*w*‖y‖^2) := by
    have hx' := Real.sqrt_le_sqrt (regularized_shift_component d t w ux ‖x‖ hd ht hw hw1 hux hx)
    have hy' := Real.sqrt_le_sqrt (regularized_shift_component d t w uy ‖y‖ hd ht hw hw1 huy hy)
    change Real.sqrt (t*w*‖x‖^2) ≤ Real.sqrt (ν*(t*ux+t*w*‖x‖^2)) at hx'
    change Real.sqrt (t*w*‖y‖^2) ≤ Real.sqrt (ν*(t*uy+t*w*‖y‖^2)) at hy'
    rw [Real.sqrt_mul htw, Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hn] at hx' hy'
    have hprod := mul_le_mul hx' hy' (by positivity) (by positivity)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htw, norm_star]
    calc
      t*w*‖x‖*‖y‖ = (Real.sqrt (t*w)*‖x‖)*(Real.sqrt (t*w)*‖y‖) := by
        linear_combination (‖x‖ * ‖y‖) * (Real.sq_sqrt htw).symm
      _ ≤ (Real.sqrt ν * Real.sqrt (t*ux+t*w*‖x‖^2)) *
          (Real.sqrt ν * Real.sqrt (t*uy+t*w*‖y‖^2)) := hprod
      _ = _ := by
        linear_combination (Real.sqrt (t*ux+t*w*‖x‖^2) *
          Real.sqrt (t*uy+t*w*‖y‖^2)) * Real.sq_sqrt hn
  exact covariance_two_component_bound _ _ _ _ _ _ _ _
    (mul_nonneg hw hvx) hpx (mul_nonneg hw hvy) hpy hm hn hfirst hsecond

end
end Nightfall.GEv6.FullRank
