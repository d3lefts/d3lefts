import RCModels
import SWStatements

/-! # Coset dephasing on a binary code -/

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.RealCond

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

/-- The code `C = Φ(F_2^σ)`. -/
abbrev binCode (Φ : (σ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) : Code ι := LinearMap.range Φ

/-- Dephasing across the cosets of `U`. -/
noncomputable def cosetDephase (U : Code ι) (M : Op ι) : Op ι := by
  classical
  exact fun x y => if x - y ∈ U then M x y else 0

end Nightfall.RealCond
