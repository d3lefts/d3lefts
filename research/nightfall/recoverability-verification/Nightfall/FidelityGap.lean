import Nightfall.ProductProfiles
import Mathlib.Analysis.MeanInequalities

namespace Nightfall.Recoverability
open Set

/-- Corollary 34's exact numerical extremum, with no derivative or
    compactness arguments. The physical attainment theorem is separate. -/
theorem fidelity_gap_maximum (p : ℝ) (hp : 1 < p) :
    ∃ z ∈ Icc (0:ℝ) 1,
      (z-z^p)/2 = (p-1)/(2*p) * p^(-1/(p-1)) ∧
      ∀ x ∈ Icc (0:ℝ) 1, (x-x^p)/2 ≤ (z-z^p)/2 := by
  let z : ℝ := p^(-1/(p-1))
  have hp0 : 0 < p := by linarith
  have hpm : 0 < p-1 := by linarith
  have hz : 0 < z := Real.rpow_pos_of_pos hp0 _
  have hz1 : z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp.le
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hpm.le)
  have hzpow : z^(p-1) = p⁻¹ := by
    dsimp [z]
    rw [← Real.rpow_mul hp0.le]
    rw [show (-1/(p-1))*(p-1) = -1 by field_simp, Real.rpow_neg_one]
  have hzp : z^p = z/p := by
    calc
      z^p = z^((p-1)+1) := by ring_nf
      _ = z/p := by rw [Real.rpow_add hz, hzpow, Real.rpow_one, div_eq_mul_inv, mul_comm]
  have hpq : p.HolderConjugate (p/(p-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  refine ⟨z,⟨hz.le,hz1⟩,?_,?_⟩
  · rw [hzp]
    change (z-z/p)/2 = (p-1)/(2*p)*z
    field_simp
  · intro x hx
    have hy := Real.young_inequality_of_nonneg
      (p:=p) (q:=p/(p-1)) (a:=x/z) (b:=1) (div_nonneg hx.1 hz.le)
      (by norm_num) hpq
    rw [mul_one,Real.div_rpow hx.1 hz.le,Real.one_rpow,hzp] at hy
    have h1 : x^p / (z/p) / p = x^p / z := by
      field_simp
    have h2 : (1:ℝ) / (p/(p-1)) = (p-1)/p := by field_simp
    rw [h1,h2] at hy
    have hy' := mul_le_mul_of_nonneg_right hy hz.le
    rw [add_mul, div_mul_cancel₀ _ hz.ne', div_mul_cancel₀ _ hz.ne'] at hy'
    rw [hzp]
    have h3 : (p-1)/p*z = z-z/p := by field_simp
    rw [h3] at hy'
    linarith
open Filter Topology in
theorem fidelity_gap_limit :
    Tendsto (fun p : ℝ => (p-1)/(2*p) * p^(-1/(p-1)))
      atTop (𝓝 (1/2)) := by
  have hl : Tendsto (fun p : ℝ => Real.log p / (p-1)) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have hneg : Tendsto (fun p : ℝ => -(Real.log p / (p-1))) atTop (𝓝 0) := by
    simpa using hl.neg
  have hexp : Tendsto (fun p : ℝ => Real.exp (-(Real.log p / (p-1)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp hneg)
  have hz : Tendsto (fun p : ℝ => p^(-1/(p-1))) atTop (𝓝 1) := by
    apply hexp.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
    rw [Real.rpow_def_of_pos hp]
    congr 1
    ring
  have hinv : Tendsto (fun p : ℝ => p⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_mul_add_inv_atTop_nhds_zero (1:ℝ) (0:ℝ) one_ne_zero
  have hs : Tendsto (fun p : ℝ => (1-p⁻¹)/2) atTop (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds.sub hinv : Tendsto (fun p : ℝ => 1-p⁻¹) atTop (𝓝 (1-0))).div_const (2:ℝ)
  have hpref : Tendsto (fun p : ℝ => (p-1)/(2*p)) atTop (𝓝 (1/2)) := by
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
    field_simp
  simpa using hpref.mul hz

end Nightfall.Recoverability
