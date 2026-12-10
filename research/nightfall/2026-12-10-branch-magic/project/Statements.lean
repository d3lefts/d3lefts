import Mathlib

namespace BranchMagic

/-- Proposition 6.6 is false without a restriction on the noise radius.
The segment is [0,1], the single readout is the identity (norm 1),
the noise bound is 1, and the decoder can be constant. -/
def prop66Counterexample : Prop :=
  ∃ readout decoder : ℝ → ℝ,
    (∀ x : ℝ, readout x = x) ∧
    (∀ x e : ℝ, 0 ≤ x → x ≤ 1 → |e| ≤ 1 →
      |x - decoder (readout x + e)| ≤ (1 : ℝ) / 2 ∧
      |x - decoder (readout x + e)| < (1 : ℝ))

end BranchMagic
