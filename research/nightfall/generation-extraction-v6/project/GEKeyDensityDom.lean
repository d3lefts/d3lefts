import GEKeyPSDTrace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder Kronecker ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Nonempty I] [Nonempty J]

def mixedUnitDensity (I : Type*) [Fintype I] [DecidableEq I] : Sq I :=
  (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) • 1

theorem mixed_unit_density_posDef : (mixedUnitDensity I).PosDef := by
  change (((Fintype.card I : ℝ)⁻¹) • (1 : Sq I)).PosDef
  exact Matrix.PosDef.one.smul (inv_pos.mpr (by exact_mod_cast Fintype.card_pos))

theorem mixed_unit_density_trace_one : (mixedUnitDensity I).trace = 1 := by
  have hc : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := I)).ne'
  rw [mixedUnitDensity, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  push_cast
  exact inv_mul_cancel₀ hc

theorem mixed_joint_trace_factor (X : Sq I) (Y : Sq J) :
    jointTrace (mixedUnitDensity (I × J)) X Y =
      jointTrace (mixedUnitDensity (I × J)) X 1 *
        jointTrace (mixedUnitDensity (I × J)) 1 Y := by
  have hi : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := I)).ne'
  have hj : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := J)).ne'
  simp only [jointTrace, mixedUnitDensity, Matrix.smul_mul, one_mul, Matrix.trace_smul,
    smul_eq_mul, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_prod]
  push_cast
  field_simp

theorem mixed_unit_density_dominates (ρ : Sq I) (hρ : ρ.PosSemidef) :
    ∃ D : ℝ, 0 ≤ D ∧ (D • mixedUnitDensity I - ρ).PosSemidef := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := I)).ne'
  refine ⟨‖ρ‖ * (Fintype.card I : ℝ), by positivity, ?_⟩
  apply Matrix.le_iff.mp
  have h : ρ ≤ algebraMap ℝ (Sq I) ‖ρ‖ :=
    IsSelfAdjoint.le_algebraMap_norm_self ρ hρ.isHermitian
  rw [Algebra.algebraMap_eq_smul_one] at h
  change ρ ≤ (‖ρ‖ * (Fintype.card I : ℝ)) •
    (((Fintype.card I : ℝ)⁻¹) • (1 : Sq I))
  rwa [smul_smul, mul_assoc, mul_inv_cancel₀ hcard, mul_one]

/-- A finite PSD order comparison also compares the weighted quadratic moments. -/
theorem density_domination_energy (ρ σ : Sq I) (D : ℝ)
    (hdom : (D • σ - ρ).PosSemidef) (Z : Sq I) :
    (tracePair ρ Z Z).re ≤ D * (tracePair σ Z Z).re := by
  have h := born_psd_pair_nonnegative hdom
    (Matrix.posSemidef_conjTranspose_mul_self Z)
  have h' := (RCLike.nonneg_iff.mp h).1
  change 0 ≤ (((D : ℂ) • σ - ρ) * (Z.conjTranspose * Z)).trace.re at h'
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at h'
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h'
  exact sub_nonneg.mp h'

theorem density_mean_sq_le_energy (ρ σ : Sq I) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) (D : ℝ) (hdom : (D • σ - ρ).PosSemidef) (Z : Sq I) :
    ‖(ρ * Z).trace‖ ^ 2 ≤ D * (tracePair σ Z Z).re := by
  have h := trace_pair_psd_cauchy ρ (1 : Sq I) Z hρ
  simp only [tracePair, Matrix.conjTranspose_one, one_mul, mul_one, ht,
     Complex.one_re, Real.sqrt_one] at h
  have hpos : 0 ≤ (tracePair ρ Z Z).re :=
    (RCLike.nonneg_iff.mp (born_psd_pair_nonnegative hρ
      (Matrix.posSemidef_conjTranspose_mul_self Z))).1
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  change ‖(ρ * Z).trace‖ ^ 2 ≤ (Real.sqrt (tracePair ρ Z Z).re) ^ 2 at hsq
  rw [Real.sq_sqrt hpos] at hsq
  exact hsq.trans (density_domination_energy ρ σ D hdom Z)

end
end Nightfall.GEv6.FullRank
