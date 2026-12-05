import GEFaithfulMeasurement

/-! The physical saturation obstruction for Proposition 6.2.
The trace pairing is the actual weighted Hilbert--Schmidt pairing,
and not a postulated Gram inequality. -/
namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def tracePair (ρ A B : Matrix I I ℂ) : ℂ :=
  (ρ * (A.conjTranspose * B)).trace

theorem trace_pair_swap {ρ : Matrix I I ℂ} (hr : ρ.IsHermitian)
    (A B : Matrix I I ℂ) : star (tracePair ρ A B) = tracePair ρ B A := by
  have hρ : ρ.conjTranspose = ρ := hr
  unfold tracePair
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hρ, Matrix.trace_mul_comm]

theorem faithful_pair_positive {ρ A : Matrix I I ℂ} (hr : ρ.PosDef) (hA : A ≠ 0) :
    0 < (tracePair ρ A A).re := by
  have h := faithful_trace hr (Matrix.posSemidef_conjTranspose_mul_self A)
    (fun hz => hA (Matrix.conjTranspose_mul_self_eq_zero.mp hz))
  exact (Complex.lt_def.mp h).1

theorem faithful_difference_square {ρ : Matrix I I ℂ} (hr : ρ.IsHermitian)
    (A B : Matrix I I ℂ) :
    (tracePair ρ (A-B) (A-B)).re =
      (tracePair ρ A A).re + (tracePair ρ B B).re - 2*(tracePair ρ A B).re := by
  have h := congrArg Complex.re (trace_pair_swap hr A B)
  have hswap : (tracePair ρ A B).re = (tracePair ρ B A).re := by simpa using h
  unfold tracePair at hswap ⊢
  simp only [Matrix.conjTranspose_sub, sub_mul, mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

theorem left_tensor_scalar [Nonempty I] [Nonempty J]
    (X : Matrix I I ℂ) (Y : Matrix J J ℂ)
    (he : X ⊗ₖ (1 : Matrix J J ℂ) = (1 : Matrix I I ℂ) ⊗ₖ Y) :
    ∃ c : ℂ, X = c • (1 : Matrix I I ℂ) := by
  let j₀ : J := Classical.choice inferInstance
  refine ⟨Y j₀ j₀, ?_⟩
  ext i k
  have h := congrArg (fun M : Matrix (I × J) (I × J) ℂ => M (i,j₀) (k,j₀)) he
  simpa [Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using h

/-- Every normalized centered pair has strictly subunit real correlation
in a faithful state. Compact attainment and phase invariance turn this
pointwise saturation obstruction into the strict maximum statement. -/
theorem faithful_local_trace_correlation_lt [Nonempty I] [Nonempty J]
    (ρ : Matrix (I × J) (I × J) ℂ) (hr : ρ.PosDef) (ht : ρ.trace = 1)
    (X : Matrix I I ℂ) (Y : Matrix J J ℂ)
    (hm : (ρ * (X ⊗ₖ (1 : Matrix J J ℂ))).trace = 0)
    (hX : (ρ * ((X.conjTranspose * X) ⊗ₖ (1 : Matrix J J ℂ))).trace = 1)
    (hY : (ρ * ((1 : Matrix I I ℂ) ⊗ₖ (Y.conjTranspose * Y))).trace = 1) :
    ((ρ * (X.conjTranspose ⊗ₖ Y)).trace).re < 1 := by
  let A := X ⊗ₖ (1 : Matrix J J ℂ)
  let B := (1 : Matrix I I ℂ) ⊗ₖ Y
  have hxx : tracePair ρ A A = 1 := by
    simpa only [tracePair,A,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,one_mul] using hX
  have hyy : tracePair ρ B B = 1 := by
    simpa only [tracePair,B,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,one_mul] using hY
  have hxy : tracePair ρ A B = (ρ * (X.conjTranspose ⊗ₖ Y)).trace := by
    simp only [tracePair,A,B,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,one_mul,mul_one]
  have hab : A ≠ B := by
    intro he
    obtain ⟨c,hc⟩ := left_tensor_scalar X Y he
    have hz : c = 0 := by
      rw [hc,Matrix.smul_kronecker,Matrix.one_kronecker_one,Matrix.mul_smul,
        mul_one,Matrix.trace_smul,ht,smul_eq_mul,mul_one] at hm
      exact hm
    simp [hc,hz] at hX
  have hp := faithful_pair_positive hr (sub_ne_zero.mpr hab)
  rw [faithful_difference_square hr.isHermitian A B, hxx, hyy, hxy] at hp
  norm_num at hp
  linarith

end
end Nightfall.GEv6.FullRank
