import GEKeyBornMoments
import GEFaithfulMeasurement
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The positive remainder in the binary-effect moment inequality. -/
theorem effect_sub_square_psd (E : Matrix I I ℂ)
    (hE : E.PosSemidef) (hC : (1 - E).PosSemidef) :
    (E - E * E).PosSemidef := by
  have hc : Commute E (1 - E) := by
    change E * (1 - E) = (1 - E) * E
    simp [mul_sub, sub_mul]
  have hp := hc.mul_nonneg hE.nonneg hC.nonneg
  simpa [mul_sub] using hp.posSemidef

theorem born_pair_nonnegative {ρ E : Matrix I I ℂ}
    (hρ : ρ.PosDef) (hE : E.PosSemidef) : 0 ≤ (ρ * E).trace := by
  by_cases he : E = 0
  · simp [he]
  · exact (faithful_trace hρ hE he).le

theorem effect_center_adjoint (E : Matrix I I ℂ) (hE : E.IsHermitian) (p : ℝ) :
    (E - (p : ℂ) • 1).conjTranspose = E - (p : ℂ) • 1 := by
  have he : E.conjTranspose = E := hE
  simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, he]

theorem centered_effect_square (E : Matrix I I ℂ) (p : ℂ) :
    (E - p • 1) * (E - p • 1) =
      E * E - p • E - (p • E - (p * p) • 1) := by
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_one,
    one_mul, smul_smul]

/-- The actual variance norm of the centered left effect is at most the
associated classical Bernoulli variance. -/
theorem born_effect_left_variance (ρ : Matrix (I × J) (I × J) ℂ)
    (hρ : ρ.PosDef) (ht : ρ.trace = 1)
    (E : Matrix I I ℂ) (hE : E.PosSemidef) (hC : (1 - E).PosSemidef)
    (p : ℝ) (hp : jointTrace ρ E 1 = (p : ℂ)) :
    (jointTrace ρ ((E - (p : ℂ) • 1).conjTranspose * (E - (p : ℂ) • 1)) 1).re
      ≤ p * (1 - p) := by
  have gap := born_pair_nonnegative hρ
    ((effect_sub_square_psd E hE hC).kronecker (Matrix.PosSemidef.one : (1 : Matrix J J ℂ).PosSemidef))
  change 0 ≤ jointTrace ρ (E - E * E) 1 at gap
  rw [joint_trace_sub_left, hp] at gap
  have hg := (RCLike.nonneg_iff.mp gap).1
  rw [RCLike.re_eq_complex_re] at hg
  have hx : jointTrace ρ ((E - (p : ℂ) • 1).conjTranspose * (E - (p : ℂ) • 1)) 1
      = jointTrace ρ (E * E) 1 - (p : ℂ) * p := by
    rw [effect_center_adjoint E hE.1 p, centered_effect_square]
    simp only [joint_trace_sub_left, joint_trace_smul_left, joint_trace_one, hp, ht]
    ring
  rw [hx]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hg ⊢
  nlinarith

/-- Right effect version, with the marginal trace on its actual tensor factor. -/
theorem born_effect_right_variance (ρ : Matrix (I × J) (I × J) ℂ)
    (hρ : ρ.PosDef) (ht : ρ.trace = 1)
    (F : Matrix J J ℂ) (hF : F.PosSemidef) (hC : (1 - F).PosSemidef)
    (p : ℝ) (hp : jointTrace ρ 1 F = (p : ℂ)) :
    (jointTrace ρ 1 ((F - (p : ℂ) • 1).conjTranspose * (F - (p : ℂ) • 1))).re
      ≤ p * (1 - p) := by
  have gap := born_pair_nonnegative hρ
    ((Matrix.PosSemidef.one : (1 : Matrix I I ℂ).PosSemidef).kronecker (effect_sub_square_psd F hF hC))
  change 0 ≤ jointTrace ρ 1 (F - F * F) at gap
  rw [joint_trace_sub_right, hp] at gap
  have hg := (RCLike.nonneg_iff.mp gap).1
  rw [RCLike.re_eq_complex_re] at hg
  have hx : jointTrace ρ 1 ((F - (p : ℂ) • 1).conjTranspose * (F - (p : ℂ) • 1))
      = jointTrace ρ 1 (F * F) - (p : ℂ) * p := by
    rw [effect_center_adjoint F hF.1 p, centered_effect_square]
    simp only [joint_trace_sub_right, joint_trace_smul_right, joint_trace_one, hp, ht]
    ring
  rw [hx]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hg ⊢
  nlinarith
end
end Nightfall.GEv6.FullRank
