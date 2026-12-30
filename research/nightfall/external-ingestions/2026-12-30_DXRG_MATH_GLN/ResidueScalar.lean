import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Nightfall.DXRG
/-- Scalar Schur-complement test obtained by applying a star PSD
    quadratic form to a vector whose leaf entries are its star entries. -/
theorem star_schur {B S : ℝ} (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 ≤ B*t^2 + 2*t*S + B*S) : S ≤ B^2 := by
  by_cases hz : B = 0
  · have ht := h (-1)
    rw [hz] at ht ⊢
    norm_num at ht ⊢
    linarith
  · have hp : 0 < B := lt_of_le_of_ne hB (Ne.symm hz)
    have ht := h (-B)
    have hs : 0 ≤ B * (B^2-S) := by nlinarith only [ht]
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hp).mp hs)

/-- Exact lower rational sum from the independently isolated 1,000 ordinates. -/
theorem thousand_square_lower :
    ((63 : ℝ)/2)^2 < (310089635001911069 : ℝ)/312500000000000 := by norm_num

theorem normalized_C_gt_31 {b : ℝ} (hb : 0 ≤ b)
    (h : (310089635001911069 : ℝ)/312500000000000 ≤ b^2) :
    31 < b-1/2 := by
  by_contra! hh
  have ha : 0 ≤ ((63 : ℝ)/2-b) := by linarith
  have ht : 0 ≤ ((63 : ℝ)/2+b) := by linarith
  have H := mul_nonneg ha ht
  nlinarith [thousand_square_lower]

theorem crossing_exact_scale (r m d c f w : ℝ) (hr : r ≠ 0) :
    (((1+1/r)*m+d)+(1/r)*r^2*((1+1/r)*m+d*(1/r))
      + c*f*((1/r)^2+1/r^2)*w)/(1/r)
      = m*r^2+m+2*(m+d)*r+2*c*f*w/r := by
  field_simp [hr]
  <;> ring

theorem separated_weil_constant (m d b j R : ℝ) (hj : 0 ≤ j) :
    3*m+2*d+2*b*j+R ≤ max (3*m+2*d) (2*b)*(1+j)+R := by
  have ha := le_max_left (3*m+2*d) (2*b)
  have hq := mul_le_mul_of_nonneg_right (le_max_right (3*m+2*d) (2*b)) hj
  nlinarith only [ha,hq]

#print axioms star_schur
#print axioms thousand_square_lower
#print axioms normalized_C_gt_31
#print axioms crossing_exact_scale
#print axioms separated_weil_constant
end Nightfall.DXRG
