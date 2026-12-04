import Mathlib.Analysis.Matrix.Order

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The Born pairing of a faithful state with a nonzero positive effect is strictly positive. -/
theorem faithful_trace {ρ E : Matrix I I ℂ} (hρ : ρ.PosDef)
    (hE : E.PosSemidef) (hne : E ≠ 0) : 0 < (ρ * E).trace := by
  obtain ⟨y, hy, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hρ.isStrictlyPositive
  have hs := hE.mul_mul_conjTranspose_same y
  have ht : (star y * y * E).trace = (y * E * y.conjTranspose).trace :=
    (trace_mul_cycle y E y.conjTranspose).symm
  rw [ht]
  apply lt_of_le_of_ne hs.trace_nonneg
  intro hz
  have hzero := hs.trace_eq_zero_iff.mp hz.symm
  lift y to (Matrix I I ℂ)ˣ using hy
  apply hne
  have he := congrArg (fun m : Matrix I I ℂ => (↑(y⁻¹) : Matrix I I ℂ) * m *
    star (↑(y⁻¹) : Matrix I I ℂ)) hzero
  simpa [← star_eq_conjTranspose, mul_assoc, ← star_mul] using he

theorem outcome_positive {ρ : Matrix (I × J) (I × J) ℂ}
    (hρ : ρ.PosDef) {E : Matrix I I ℂ} {F : Matrix J J ℂ}
    (hE : E.PosSemidef) (hF : F.PosSemidef) (e : E ≠ 0) (f : F ≠ 0) :
    0 < (ρ * (E ⊗ₖ F)).trace := by
  apply faithful_trace hρ (hE.kronecker hF)
  intro hz
  have ht := congrArg Matrix.trace hz
  rw [trace_kronecker, trace_zero] at ht
  exact (mul_ne_zero (fun he => e (hE.trace_eq_zero_iff.mp he))
    (fun hf => f (hF.trace_eq_zero_iff.mp hf))) ht

/-- Every pair of active outcomes agrees. Fixing either active outcome forces a single key. -/
theorem perfect_keys_constant {X Y K : Type*} (E : X → Matrix I I ℂ)
    (F : Y → Matrix J J ℂ) (a : X → K) (b : Y → K)
    {ρ : Matrix (I × J) (I × J) ℂ} (hρ : ρ.PosDef)
    (hE : ∀ x, (E x).PosSemidef) (hF : ∀ y, (F y).PosSemidef)
    (hx : ∃ x, E x ≠ 0) (hy : ∃ y, F y ≠ 0)
    (agree : ∀ x y, 0 < (ρ * (E x ⊗ₖ F y)).trace → a x = b y) :
    ∃ k, (∀ x, E x ≠ 0 → a x = k) ∧ (∀ y, F y ≠ 0 → b y = k) := by
  obtain ⟨x₀, ex⟩ := hx
  obtain ⟨y₀, fy⟩ := hy
  have h x y e f := agree x y (outcome_positive hρ (hE x) (hF y) e f)
  exact ⟨b y₀, fun x e => h x y₀ e fy,
    fun y f => (h x₀ y ex f).symm.trans (h x₀ y₀ ex fy)⟩

end
end Nightfall.GEv6.FullRank
