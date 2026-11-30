import Mathlib.Basic.Real.Basic

namespace PilotMathlib
theorem core (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  mul_nonneg ha hb
end PilotMathlib
