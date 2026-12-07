import GEUnreadPosterior

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {K Y : Type*} [Fintype K] [Fintype Y] [DecidableEq K] [DecidableEq Y]

/-- Conditional joint entropy in a fixed first-coordinate fiber equals
entropy of its second-coordinate image, including zero-mass fibers. -/
theorem first_fiber_entropy_eq (q : K × Y → ℝ) (k : K) :
    entropy (conditionalMass Prod.fst q k) =
      entropy (sliceMass Prod.snd (conditionalMass Prod.fst q k)) := by
  symm
  apply entropy_of_injective_support
  intro x hx y hy he
  have hxk : x.1 = k := by
    by_contra h
    exact hx (by simp [conditionalMass,h])
  have hyk : y.1 = k := by
    by_contra h
    exact hy (by simp [conditionalMass,h])
  exact Prod.ext (hxk.trans hyk.symm) he

/-- Conditional joint entropy in a fixed second-coordinate fiber equals
entropy of its first-coordinate image. -/
theorem second_fiber_entropy_eq (q : K × Y → ℝ) (y : Y) :
    entropy (conditionalMass Prod.snd q y) =
      entropy (sliceMass Prod.fst (conditionalMass Prod.snd q y)) := by
  symm
  apply entropy_of_injective_support
  intro x hx x' hx' he
  have hxy : x.2 = y := by
    by_contra h
    exact hx (by simp [conditionalMass,h])
  have hx'y : x'.2 = y := by
    by_contra h
    exact hx' (by simp [conditionalMass,h])
  exact Prod.ext he (hxy.trans hx'y.symm)

/-- The common label's entropy loss equals read information. Both sides
use the exact conditional marginals of the same observed joint law. -/
theorem joint_read_entropy_drift (q : K × Y → ℝ) (hq : ∀ x, 0 ≤ q x) :
    entropy (sliceMass Prod.fst q) -
      (∑ y, sliceMass Prod.snd q y *
        entropy (sliceMass Prod.fst (conditionalMass Prod.snd q y))) =
    entropy (sliceMass Prod.snd q) -
      (∑ k, sliceMass Prod.fst q k *
        entropy (sliceMass Prod.snd (conditionalMass Prod.fst q k))) := by
  have hk := entropy_coarsening Prod.fst q hq
  have hy := entropy_coarsening Prod.snd q hq
  simp only [first_fiber_entropy_eq] at hk
  simp only [second_fiber_entropy_eq] at hy
  linarith

end
end Nightfall.GEv6
