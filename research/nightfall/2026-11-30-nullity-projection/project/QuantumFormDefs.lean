import Mathlib
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

namespace Nightfall.AllOrder
open Finset
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

-- Exact definitions extracted unchanged from AllOrderMask and AllOrderMaskCost.
noncomputable def cubeForm (c : (I → A) → ℝ) (u : I → A → ℝ) : ℝ :=
  ∑ a, c a * ∏ i, u i (a i)

def CubeBound (c : (I → A) → ℝ) (K : ℝ) : Prop :=
  ∀ u : I → A → ℝ, (∀ i a, |u i a| ≤ 1) → |cubeForm c u| ≤ K
end Nightfall.AllOrder
