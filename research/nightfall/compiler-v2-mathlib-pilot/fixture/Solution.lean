import PilotCore

namespace PilotMathlib
theorem endpoint (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : 0 ≤ a * b + c * d :=
  add_nonneg (core a b ha hb) (core c d hc hd)
end PilotMathlib
