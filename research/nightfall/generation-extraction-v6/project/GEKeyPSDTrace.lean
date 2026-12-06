import GEKeyEffectVariance
import GEFaithfulCorrelationCompact

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker InnerProductSpace
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem born_psd_pair_nonnegative {ρ E : Sq I}
    (hρ : ρ.PosSemidef) (hE : E.PosSemidef) : 0 ≤ (ρ * E).trace := by
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have hs := hE.mul_mul_conjTranspose_same y
  have ht : (star y * y * E).trace = (y * E * y.conjTranspose).trace :=
    (trace_mul_cycle y E y.conjTranspose).symm
  rw [ht]
  exact hs.trace_nonneg

/-- The semidefinite trace pairing obeys Cauchy-Schwarz even on its
null space, so degenerate normalized observables need no extra premise. -/
theorem trace_pair_psd_cauchy (ρ A B : Sq I) (hρ : ρ.PosSemidef) :
    ‖tracePair ρ A B‖ ≤ Real.sqrt (tracePair ρ A A).re *
        Real.sqrt (tracePair ρ B B).re := by
  letI : SeminormedAddCommGroup (Sq I) := Matrix.toMatrixSeminormedAddCommGroup ρ hρ
  letI : InnerProductSpace ℂ (Sq I) := Matrix.toMatrixInnerProductSpace ρ hρ
  have h := norm_inner_le_norm (𝕜:=ℂ) A B
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ) A, norm_eq_sqrt_re_inner (𝕜:=ℂ) B] at h
  have eq (X Y : Sq I) : inner ℂ X Y = tracePair ρ X Y := by
    change (Y * ρ * X.conjTranspose).trace = (ρ * (X.conjTranspose * Y)).trace
    calc
      _ = (ρ * X.conjTranspose * Y).trace :=
        (Matrix.trace_mul_cycle ρ X.conjTranspose Y).symm
      _ = _ := by rw [mul_assoc]
  rw [eq,eq,eq] at h
  simpa only [RCLike.re_eq_complex_re] using h

/-- The actual variance norm of the centered left effect is at most the
associated classical Bernoulli variance. -/
theorem born_psd_effect_left_variance (ρ : Matrix (I × J) (I × J) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (E : Matrix I I ℂ) (hE : E.PosSemidef) (hC : (1 - E).PosSemidef)
    (p : ℝ) (hp : jointTrace ρ E 1 = (p : ℂ)) :
    (jointTrace ρ ((E - (p : ℂ) • 1).conjTranspose * (E - (p : ℂ) • 1)) 1).re
      ≤ p * (1 - p) := by
  have gap := born_psd_pair_nonnegative hρ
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
theorem born_psd_effect_right_variance (ρ : Matrix (I × J) (I × J) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (F : Matrix J J ℂ) (hF : F.PosSemidef) (hC : (1 - F).PosSemidef)
    (p : ℝ) (hp : jointTrace ρ 1 F = (p : ℂ)) :
    (jointTrace ρ 1 ((F - (p : ℂ) • 1).conjTranspose * (F - (p : ℂ) • 1))).re
      ≤ p * (1 - p) := by
  have gap := born_psd_pair_nonnegative hρ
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
