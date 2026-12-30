import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Nightfall.DXRG

/-- A rigorous lower interval b > 1.174 for a*coth(a) at a=log 7/sqrt 7
    reduces the stated normalized obstruction to this exact inequality.
    The transcendental enclosure itself is the separate FLINT receipt. -/
theorem inverse_window_5866 {C F b : ℝ} (hF : 0 < F)
    (hb : (1174 : ℝ) / 1000 < b)
    (hbound : b / ((1 : ℝ) / 5000) - 4 ≤ C / F) :
    (5866 : ℝ) < C / F := by
  have hmul : b / ((1 : ℝ) / 5000) = 5000*b := by ring
  rw [hmul] at hbound
  linarith

/-- Uniform finite overhead in the gap and prime-spike comparison. -/
theorem overhead_rational :
    (7 : ℚ)/4 + 1/(1-((1:ℚ)/1000)/2) < 4 ∧
    (3 : ℚ)/(1-((1:ℚ)/1000)/2) + 1/2 < 4 := by norm_num

#print axioms inverse_window_5866
#print axioms overhead_rational
end Nightfall.DXRG
