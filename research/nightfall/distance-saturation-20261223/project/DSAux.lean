import Mathlib

namespace Nightfall.DistanceSaturation

theorem zmod2_eq_one (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  revert x
  decide

end Nightfall.DistanceSaturation
