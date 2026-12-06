import GEKeyPSDTrace
import GEKeyBornCovariance

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Nonempty I] [Nonempty J]

theorem psd_maximal_correlation_values_bounded (ρ : Sq (I × J)) (hρ : ρ.PosSemidef) :
    BddAbove (insert 0 (maximalCorrelationValues ρ)) := by
  refine ⟨1, ?_⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · norm_num
  · obtain ⟨U,V,_,_,hU,hV,rfl⟩ := hz
    have h := trace_pair_psd_cauchy ρ (localLeft (J:=J) U) (localRight (I:=I) V) hρ
    rw [localLeft_norm_trace, localRight_norm_trace, local_cross_trace, hU, hV] at h
    simpa using h

theorem psd_quantum_maximal_correlation_nonnegative (ρ : Sq (I × J)) (hρ : ρ.PosSemidef) :
    0 ≤ quantumMaximalCorrelation ρ := by
  unfold quantumMaximalCorrelation
  exact le_csSup (psd_maximal_correlation_values_bounded ρ hρ) (Set.mem_insert _ _)

theorem psd_centered_operator_covariance_le (ρ : Sq (I × J))
    (hρ : ρ.PosSemidef) (X : Sq I) (Y : Sq J)
    (hX : jointTrace ρ X 1 = 0) (hY : jointTrace ρ 1 Y = 0) :
    ‖jointTrace ρ X.conjTranspose Y‖ ≤ quantumMaximalCorrelation ρ *
      Real.sqrt (localEnergy ρ (localLeft (J:=J)) X) *
      Real.sqrt (localEnergy ρ (localRight (I:=I)) Y) := by
  let ex := localEnergy ρ (localLeft (J:=J)) X
  let ey := localEnergy ρ (localRight (I:=I)) Y
  have heX : 0 ≤ ex := (RCLike.nonneg_iff.mp
    (born_psd_pair_nonnegative hρ (Matrix.posSemidef_conjTranspose_mul_self (localLeft (J:=J) X)))).1
  have heY : 0 ≤ ey := (RCLike.nonneg_iff.mp
    (born_psd_pair_nonnegative hρ (Matrix.posSemidef_conjTranspose_mul_self (localRight (I:=I) Y)))).1
  have hcs := trace_pair_psd_cauchy ρ (localLeft (J:=J) X) (localRight (I:=I) Y) hρ
  rw [local_cross_trace] at hcs
  change ‖jointTrace ρ X.conjTranspose Y‖ ≤ Real.sqrt ex * Real.sqrt ey at hcs
  by_cases hzX : ex = 0
  · change ‖jointTrace ρ X.conjTranspose Y‖ ≤ _ * Real.sqrt ex * Real.sqrt ey
    simpa [hzX] using hcs
  by_cases hzY : ey = 0
  · change ‖jointTrace ρ X.conjTranspose Y‖ ≤ _ * Real.sqrt ex * Real.sqrt ey
    simpa [hzY] using hcs
  have hxp : 0 < ex := lt_of_le_of_ne heX (Ne.symm hzX)
  have hyp : 0 < ey := lt_of_le_of_ne heY (Ne.symm hzY)
  let a := Real.sqrt ex
  let b := Real.sqrt ey
  have hap : 0 < a := Real.sqrt_pos.2 hxp
  have hbp : 0 < b := Real.sqrt_pos.2 hyp
  let X' : Sq I := a⁻¹ • X
  let Y' : Sq J := b⁻¹ • Y
  have hl : jointTrace ρ X' 1 = 0 := by
    change jointTrace ρ ((a⁻¹ : ℝ) • X) 1 = 0
    change jointTrace ρ (((a⁻¹ : ℝ) : ℂ) • X) 1 = 0
    simp [joint_trace_smul_left, hX]
  have hr : jointTrace ρ 1 Y' = 0 := by
    change jointTrace ρ (1 : Sq I) (((b⁻¹ : ℝ) : ℂ) • Y) = 0
    simp [joint_trace_smul_right, hY]
  have hnx : localEnergy ρ (localLeft (J:=J)) X' = 1 := by
    rw [show X' = a⁻¹ • X from rfl, left_energy_scale]
    change a⁻¹ ^ 2 * ex = 1
    rw [inv_pow, show a ^ 2 = ex from Real.sq_sqrt hxp.le, inv_mul_cancel₀ hxp.ne']
  have hny : localEnergy ρ (localRight (I:=I)) Y' = 1 := by
    rw [show Y' = b⁻¹ • Y from rfl, right_energy_scale]
    change b⁻¹ ^ 2 * ey = 1
    rw [inv_pow, show b ^ 2 = ey from Real.sq_sqrt hyp.le, inv_mul_cancel₀ hyp.ne']
  have hnxc : jointTrace ρ (X'.conjTranspose * X') 1 = 1 := by
    rw [show jointTrace ρ (X'.conjTranspose * X') 1 = _ from
      (localLeft_norm_trace ρ X').symm, ← trace_pair_real _ _ hρ.isHermitian]
    change ((localEnergy ρ (localLeft (J:=J)) X' : ℝ) : ℂ) = 1
    simp [hnx]
  have hnyc : jointTrace ρ 1 (Y'.conjTranspose * Y') = 1 := by
    rw [show jointTrace ρ 1 (Y'.conjTranspose * Y') = _ from
      (localRight_norm_trace ρ Y').symm, ← trace_pair_real _ _ hρ.isHermitian]
    change ((localEnergy ρ (localRight (I:=I)) Y' : ℝ) : ℂ) = 1
    simp [hny]
  have hbd := psd_maximal_correlation_values_bounded ρ hρ
  have hcap : ‖jointTrace ρ X'.conjTranspose Y'‖ ≤ quantumMaximalCorrelation ρ := by
    unfold quantumMaximalCorrelation
    exact le_csSup hbd (Set.mem_insert_of_mem _ ⟨X', Y', hl, hr, hnxc, hnyc, rfl⟩)
  have hxa : (a : ℂ) • X' = X := by
    change a • (a⁻¹ • X) = X
    rw [smul_smul, mul_inv_cancel₀ hap.ne', one_smul]
  have hyb : (b : ℂ) • Y' = Y := by
    change b • (b⁻¹ • Y) = Y
    rw [smul_smul, mul_inv_cancel₀ hbp.ne', one_smul]
  have hz : jointTrace ρ X.conjTranspose Y =
      ((a : ℂ) * (b : ℂ)) * jointTrace ρ X'.conjTranspose Y' := by
    calc
      jointTrace ρ X.conjTranspose Y =
          jointTrace ρ (((a : ℂ) • X').conjTranspose) ((b : ℂ) • Y') := by rw [hxa, hyb]
      _ = _ := by
        rw [Matrix.conjTranspose_smul]
        simp only [Complex.star_def, Complex.conj_ofReal]
        change jointTrace ρ ((a : ℂ) • X'.conjTranspose) ((b : ℂ) • Y') = _
        rw [joint_trace_smul_left, joint_trace_smul_right, mul_assoc]
  calc
    ‖jointTrace ρ X.conjTranspose Y‖ =
        a * b * ‖jointTrace ρ X'.conjTranspose Y'‖ := by
          rw [hz, norm_mul, norm_mul]
          simp [abs_of_pos hap, abs_of_pos hbp]
    _ ≤ a * b * quantumMaximalCorrelation ρ :=
      mul_le_mul_of_nonneg_left hcap (mul_nonneg hap.le hbp.le)
    _ = _ := by unfold a b ex ey; ring


end
end Nightfall.GEv6.FullRank
