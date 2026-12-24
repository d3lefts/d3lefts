import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-! # Trace distance and conditioned states -/

open Matrix ComplexOrder

namespace Nightfall.RealCond

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A density matrix: positive semidefinite with trace one. -/
def IsDensity (M : Matrix n n ℂ) : Prop := M.PosSemidef ∧ M.trace = 1

/-- Trace distance of Hermitian matrices: half the sum of the absolute values of the eigenvalues
of the difference (counted with multiplicity). It is `0` by convention if `A - B` is not
Hermitian. -/
noncomputable def traceDist (A B : Matrix n n ℂ) : ℝ := by
  classical
  exact if h : (A - B).IsHermitian then (∑ i, |h.eigenvalues i|) / 2 else 0

/-- The state after a successful projection, `PσP / Tr(Pσ)`. -/
noncomputable def conditioned (P S : Matrix n n ℂ) : Matrix n n ℂ :=
  ((P * S).trace)⁻¹ • (P * S * P)

end Nightfall.RealCond
