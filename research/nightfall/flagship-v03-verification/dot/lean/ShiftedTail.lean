import ShiftedSeries

open Complex
open scoped Topology
open Filter
namespace Nightfall.PrimeZeta

/-- The remainder after subtracting the linear prime-zeta term admits a
locally summable p-series majorant all the way to Re(s)>-1. -/
theorem norm_shiftRemainder_le {p : ℕ} (hp : 2 ≤ p) {s : ℂ} {B a : ℝ}
    (hs : ‖s‖ ≤ B) (ha : a ≤ s.re) :
    ‖shiftRemainder p s‖ ≤ (4 * B ^ 2 * Real.exp B + B) * (p : ℝ) ^ (-(a + 2)) := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < p := by omega
  have hpr0 : (0 : ℝ) < p := by positivity
  have hpinv : ‖(p : ℂ)⁻¹‖ = (p : ℝ)⁻¹ := by simp
  have hpinvb : ‖(p : ℂ)⁻¹‖ ≤ 1 / 2 := by
    rw [hpinv, one_div, inv_le_inv₀ hpr0 (by norm_num : (0:ℝ)<2)]
    exact hpr
  have hfactor : ‖(p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-a) := by
    rw [norm_natCast_cpow_of_pos hp0, neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg ha)
  have hC : 0 ≤ 4 * B ^ 2 * Real.exp B + B := by
    have := (norm_nonneg s).trans hs
    positivity
  unfold shiftRemainder
  rw [norm_mul]
  calc
    _ ≤ (p : ℝ)^(-a) * ((4 * B ^ 2 * Real.exp B + B) * ‖(p : ℂ)⁻¹‖^2) :=
      mul_le_mul hfactor (norm_shift_sublinear hs hpinvb) (norm_nonneg _) (Real.rpow_nonneg hpr0.le _)
    _ = _ := by
      have hi : ((p : ℝ)⁻¹)^2 = (p : ℝ)^(-(2 : ℝ)) := by
        rw [Real.rpow_neg hpr0.le]
        norm_num [inv_pow]
      rw [hpinv, hi, show -(a+2) = -a + -(2 : ℝ) by ring, Real.rpow_add hpr0]
      ring

/-- The sum of the actual first-order remainders is holomorphic in the
larger half-plane. No continuation of prime zeta is assumed here. -/
theorem analyticAt_shiftRemainder_tsum (s : ℂ) (hs : -1 < s.re) :
    AnalyticAt ℂ (fun z => ∑' p : {n : ℕ // n.Prime}, shiftRemainder p.val z) s := by
  let a : ℝ := (s.re - 1) / 2
  let B : ℝ := ‖s‖ + 1
  let U : Set ℂ := {z | a < z.re ∧ ‖z‖ < B}
  have ha : -1 < a := by dsimp [a]; linarith
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := by change a < s.re ∧ ‖s‖ < B; dsimp [a,B]; constructor <;> linarith
  have hsum : Summable (fun p : {n : ℕ // n.Prime} =>
      (4 * B ^ 2 * Real.exp B + B) * (p.val : ℝ) ^ (-(a + 2))) := by
    exact ((Real.summable_nat_rpow.mpr (by linarith : -(a + 2) < -1)).subtype _).mul_left _
  have hF (p : {n : ℕ // n.Prime}) : DifferentiableOn ℂ (shiftRemainder p.val) U := by
    have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    have heq : shiftRemainder p.val = fun z =>
        exp (log (p.val : ℂ) * (-z)) *
          (exp (z * (-log (1 - (p.val : ℂ)⁻¹))) - 1 - z * (p.val : ℂ)⁻¹) := by
      funext z
      simp [shiftRemainder, cpow_def_of_ne_zero hp]
    rw [heq]
    fun_prop
  exact (Complex.differentiableOn_tsum_of_summable_norm hsum hF hU
    (fun p z hz => norm_shiftRemainder_le p.property.two_le hz.2.le hz.1.le)).analyticOnNhd hU s hsU



theorem shift_summand_split {p : ℕ} (hp : 2 ≤ p) (s : ℂ) :
    ((p : ℂ) - 1)^(-s) - (p : ℂ)^(-s) =
      s * (p : ℂ)^(-(s+1)) + shiftRemainder p s := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlog : log (1 - (p : ℂ)⁻¹) = log ((p : ℂ) - 1) - log (p : ℂ) := by
    have hfrac : 1 - (p : ℝ)⁻¹ = ((p : ℝ)-1)/(p : ℝ) := by field_simp
    have hpos : (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by rw [hfrac]; positivity
    calc
      _ = ((Real.log (1 - (p : ℝ)⁻¹) : ℝ) : ℂ) := by rw [ofReal_log hpos]; push_cast; rfl
      _ = _ := by
        rw [hfrac, Real.log_div hpm.ne' hp0.ne', ofReal_sub,
          ofReal_log hpm.le, ofReal_log hp0.le]
        push_cast
        rfl
  have hpow : ((p : ℂ) - 1)^(-s) = (p : ℂ)^(-s) * exp (s * (-log (1 - (p : ℂ)⁻¹))) := by
    have hpmC : (p : ℂ) - 1 ≠ 0 := by exact_mod_cast hpm.ne'
    rw [cpow_def_of_ne_zero hpmC, cpow_def_of_ne_zero hpC, ← exp_add, hlog]
    congr 1
    ring
  have hpow' : (p : ℂ)^(-(s+1)) = (p : ℂ)^(-s) * (p : ℂ)⁻¹ := by
    rw [neg_add, cpow_add _ _ hpC, cpow_neg_one]
  rw [hpow, hpow', shiftRemainder]
  ring

/-- Exact identity on the initial domain of the literal shifted sum. -/
theorem shiftedPrimeSeries_split (s : ℂ) (hs : 0 < s.re) :
    shiftedPrimeSeries s =
      s * primeSeries (s + 1) + ∑' p : {n : ℕ // n.Prime}, shiftRemainder p.val s := by
  have hP : Summable (fun p : {n : ℕ // n.Prime} => (p.val : ℂ)^(-(s+1))) := by
    apply (Real.summable_nat_rpow.mpr (show -(s.re+1) < -1 by linarith)).subtype _ |>.of_norm_bounded
    intro p
    rw [norm_natCast_cpow_of_pos p.property.pos, neg_re, add_re, one_re]
    rfl
  let B : ℝ := ‖s‖
  have hH : Summable (fun p : {n : ℕ // n.Prime} => shiftRemainder p.val s) := by
    apply (((Real.summable_nat_rpow.mpr (show -(s.re+2) < -1 by linarith)).subtype
      (fun n : ℕ => n.Prime)).mul_left (4 * B ^ 2 * Real.exp B + B)).of_norm_bounded
    intro p
    exact norm_shiftRemainder_le p.property.two_le le_rfl le_rfl
  unfold shiftedPrimeSeries primeSeries
  simp_rw [shift_summand_split (Nat.Prime.two_le (Subtype.property _))]
  rw [((hP.mul_left s).tsum_add hH), ← tsum_mul_left]

#print axioms analyticAt_shiftRemainder_tsum
#print axioms shiftedPrimeSeries_split
end Nightfall.PrimeZeta
