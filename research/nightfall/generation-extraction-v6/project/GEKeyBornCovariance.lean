import GEFaithfulCorrelationManuscript
import GEKeyEffectVariance

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Nonempty I] [Nonempty J]

theorem left_energy_scale (ρ : Sq (I × J)) (r : ℝ) (X : Sq I) :
    localEnergy ρ (localLeft (J:=J)) (r • X) =
      r^2 * localEnergy ρ (localLeft (J:=J)) X := by
  apply local_energy_scale
  intro s x
  exact Matrix.smul_kronecker (s : ℂ) x (1 : Sq J)

theorem right_energy_scale (ρ : Sq (I × J)) (r : ℝ) (Y : Sq J) :
    localEnergy ρ (localRight (I:=I)) (r • Y) =
      r^2 * localEnergy ρ (localRight (I:=I)) Y := by
  apply local_energy_scale
  intro s y
  exact Matrix.kronecker_smul (s : ℂ) (1 : Sq I) y

/-- The defining normalized optimization bounds every centered pair at its actual energy. -/
theorem centered_operator_covariance_le (ρ : Sq (I × J))
    (hρ : ρ.PosDef) (ht : ρ.trace = 1) (X : Sq I) (Y : Sq J)
    (hX : jointTrace ρ X 1 = 0) (hY : jointTrace ρ 1 Y = 0) :
    ‖jointTrace ρ X.conjTranspose Y‖ ≤ quantumMaximalCorrelation ρ *
      Real.sqrt (localEnergy ρ (localLeft (J:=J)) X) *
      Real.sqrt (localEnergy ρ (localRight (I:=I)) Y) := by
  by_cases hzX : X = 0
  · simp [hzX, jointTrace, localEnergy, tracePair, localLeft]
  by_cases hzY : Y = 0
  · simp [hzY, jointTrace, localEnergy, tracePair, localRight]
  let ex := localEnergy ρ (localLeft (J:=J)) X
  let ey := localEnergy ρ (localRight (I:=I)) Y
  have hxp : 0 < ex :=
    local_energy_positive ρ hρ _ localLeft_injective (by simp [localLeft]) X hzX
  have hyp : 0 < ey :=
    local_energy_positive ρ hρ _ localRight_injective (by simp [localRight]) Y hzY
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
  obtain ⟨m, _, hm⟩ := manuscript_faithful_maximal_correlation_lt_one ρ hρ ht
  have hbd : BddAbove (insert 0 (maximalCorrelationValues ρ)) := by
    refine ⟨max 0 m, ?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact le_max_left _ _
    · obtain ⟨U, V, hu, _, hnu, hnv, rfl⟩ := hz
      exact (hm U V hu hnu hnv).trans (le_max_right _ _)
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

/-- Measured binary covariance is bounded by quantum maximal correlation
times the classical Bernoulli standard deviations. -/
theorem born_binary_covariance_le (ρ : Sq (I × J)) (hρ : ρ.PosDef)
    (ht : ρ.trace = 1) (E : Sq I) (F : Sq J)
    (he : E.PosSemidef) (hce : (1-E).PosSemidef)
    (hf : F.PosSemidef) (hcf : (1-F).PosSemidef)
    (p q : ℝ) (hp : jointTrace ρ E 1 = p) (hq : jointTrace ρ 1 F = q)
    (hm : 0 ≤ quantumMaximalCorrelation ρ) :
    (jointTrace ρ E F).re - p*q ≤ quantumMaximalCorrelation ρ *
      (Real.sqrt (p*(1-p)) * Real.sqrt (q*(1-q))) := by
  let X := E - (p : ℂ) • 1
  let Y := F - (q : ℂ) • 1
  obtain ⟨hmx,hmy⟩ := joint_trace_centered_means ρ ht E F p q hp hq
  have hbound := centered_operator_covariance_le ρ hρ ht X Y hmx hmy
  have hXh : X.conjTranspose = X := effect_center_adjoint E he.1 p
  rw [hXh] at hbound
  have hc : jointTrace ρ X Y = jointTrace ρ E F - (p : ℂ) * q :=
    joint_trace_centered_covariance ρ ht E F p q hp hq
  have hvX : localEnergy ρ (localLeft (J:=J)) X ≤ p*(1-p) := by
    unfold localEnergy
    rw [localLeft_norm_trace]
    exact born_effect_left_variance ρ hρ ht E he hce p hp
  have hvY : localEnergy ρ (localRight (I:=I)) Y ≤ q*(1-q) := by
    unfold localEnergy
    rw [localRight_norm_trace]
    exact born_effect_right_variance ρ hρ ht F hf hcf q hq
  have hh : (jointTrace ρ X Y).re = (jointTrace ρ E F).re - p*q := by
    rw [hc]
    simp [Complex.mul_re]
  rw [← hh]
  calc
    _ ≤ ‖jointTrace ρ X Y‖ := Complex.re_le_norm _
    _ ≤ _ := hbound
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt hvX) (Real.sqrt_le_sqrt hvY)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hm
end
end Nightfall.GEv6.FullRank
