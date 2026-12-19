import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Complex ArithmeticFunction
open scoped ArithmeticFunction
namespace Nightfall.PrimeZeta

noncomputable def mangoldtTerm (z : ℂ) (j : ℕ) : ℂ :=
  LSeries.term (fun n => (vonMangoldt n : ℂ)) z j

/-- A geometric bound for the zeta logarithmic derivative on right half-planes,
derived from the actual absolutely convergent von Mangoldt L-series. -/
theorem norm_logDeriv_riemannZeta_le (z : ℂ) (hz : 2 ≤ z.re) :
    ‖logDeriv riemannZeta z‖ ≤
      (∑' j : ℕ, ‖mangoldtTerm 2 j‖) * (2 : ℝ) ^ (2 - z.re) := by
  have hz1 : 1 < z.re := by linarith
  have hs : Summable (fun j : ℕ => ‖mangoldtTerm 2 j‖) :=
    summable_norm_iff.mpr (LSeriesSummable_vonMangoldt (by norm_num : 1 < (2 : ℂ).re))
  have hsum : HasSum (mangoldtTerm z) (-logDeriv riemannZeta z) := by
    have h := LSeriesSummable_vonMangoldt hz1
    rw [logDeriv_apply, ← neg_div, ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz1]
    exact h.hasSum
  have he (j : ℕ) : ‖mangoldtTerm z j‖ ≤ ‖mangoldtTerm 2 j‖ * (2 : ℝ) ^ (2 - z.re) := by
    by_cases hj : 2 ≤ j
    · have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
      have hj0 : (0 : ℝ) < j := by linarith
      have hjn : j ≠ 0 := by omega
      simp only [mangoldtTerm, LSeries.norm_term_eq, if_neg hjn]
      rw [show (2 : ℂ).re = 2 by norm_num]
      have hg : (j : ℝ) ^ (2 - z.re) ≤ (2 : ℝ) ^ (2 - z.re) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (2 : ℝ)) hj' (by linarith)
      calc
        _ = (‖(vonMangoldt j : ℂ)‖ / (j : ℝ) ^ (2 : ℝ)) *
              (j : ℝ) ^ (2 - z.re) := by
          rw [sub_eq_add_neg, Real.rpow_add hj0, Real.rpow_neg hj0.le]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
    · have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl <;> simp [mangoldtTerm]
  have h := hsum.norm_le_of_bounded (hs.mul_right ((2:ℝ)^(2-z.re))).hasSum he
  simpa only [norm_neg, tsum_mul_right] using h


noncomputable def mobiusLogDeriv (m : ℕ) (w : ℂ) : ℂ :=
  (moebius m : ℂ) * logDeriv riemannZeta ((m : ℂ) * w)

/-- The Möbius log-derivative tail itself (not a proxy series) is
holomorphic on any strict half-plane to the right of its cutoff. -/
theorem mobiusLogDeriv_tail_control {a : ℝ} (ha : 0 < a) (N : ℕ)
    (hN : 2 ≤ (N : ℝ) * a) :
    (∀ w : ℂ, a < w.re → Summable (fun j : ℕ => mobiusLogDeriv j w)) ∧
      AnalyticOnNhd ℂ (fun w => ∑' j : ℕ, mobiusLogDeriv (j+N) w) {w | a < w.re} := by
  let C := ∑' j : ℕ, ‖mangoldtTerm 2 j‖
  let b : ℝ := (2 : ℝ)^(-a)
  have hb : 0 ≤ b := by positivity
  have hb1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hC : 0 ≤ C := tsum_nonneg fun _ => norm_nonneg _
  let M : ℝ := C * (2:ℝ)^(2-(N:ℝ)*a)
  have hsum : Summable (fun j : ℕ => M*b^j) := (summable_geometric_of_lt_one hb hb1).mul_left _
  have hU : IsOpen {w : ℂ | a < w.re} := isOpen_lt continuous_const continuous_re
  have hmul (j : ℕ) (w : ℂ) :
      (((j+N : ℕ) : ℂ) * w).re = ((j+N : ℕ) : ℝ) * w.re := by simp [mul_re]
  have hhalf (j : ℕ) {w : ℂ} (hw : a < w.re) :
      2 ≤ (((j+N : ℕ) : ℂ) * w).re := by
    rw [hmul]
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ) by positivity) (show 0 ≤ w.re by linarith),
      mul_nonneg (show 0 ≤ (N:ℝ) by positivity) (show 0 ≤ w.re - a by linarith)]
  have hF (j : ℕ) : DifferentiableOn ℂ (mobiusLogDeriv (j+N)) {w | a < w.re} := by
    intro w hw
    have hside : 1 < (((j+N : ℕ) : ℂ) * w).re := by linarith [hhalf j hw]
    have hone : ((j+N : ℕ) : ℂ) * w ≠ 1 := by
      intro h
      rw [h] at hside
      norm_num at hside
    have hζ := analyticOn_riemannZeta _ hone
    have hlog : AnalyticAt ℂ (logDeriv riemannZeta) (((j+N : ℕ) : ℂ) * w) :=
      hζ.deriv.div hζ (riemannZeta_ne_zero_of_one_lt_re hside)
    exact ((analyticAt_const.mul (hlog.comp (by fun_prop))) :
      AnalyticAt ℂ (mobiusLogDeriv (j+N)) w).differentiableAt.differentiableWithinAt
  have hmajor (j : ℕ) (w : ℂ) (hw : a < w.re) :
      ‖mobiusLogDeriv (j+N) w‖ ≤ M*b^j := by
    have hμ : ‖(moebius (j+N) : ℂ)‖ ≤ 1 := by
      simpa using (show (|(moebius (j+N) : ℤ)| : ℝ) ≤ 1 by exact_mod_cast abs_moebius_le_one)
    have hleft : ((j+N : ℕ) : ℝ)*a ≤ (((j+N : ℕ) : ℂ)*w).re := by
      rw [hmul]
      gcongr
    unfold mobiusLogDeriv
    rw [norm_mul]
    calc
      _ ≤ 1 * (C * (2 : ℝ)^(2-(((j+N : ℕ) : ℂ)*w).re)) :=
        mul_le_mul hμ (norm_logDeriv_riemannZeta_le _ (hhalf j hw)) (norm_nonneg _) zero_le_one
      _ ≤ C * (2 : ℝ)^(2-((j+N : ℕ) : ℝ)*a) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hC
      _ = M * b^j := by
        dsimp [M,b]
        have he : 2 - ((j+N : ℕ) : ℝ)*a = (2-(N:ℝ)*a) + (-a)*(j:ℝ) := by push_cast; ring
        rw [he, Real.rpow_add (by norm_num : 0 < (2:ℝ)),
          Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)), Real.rpow_natCast]
        ring
  refine ⟨?_, (Complex.differentiableOn_tsum_of_summable_norm hsum hF hU hmajor).analyticOnNhd hU⟩
  intro w hw
  exact (summable_nat_add_iff N).mp (hsum.of_norm_bounded (fun j => hmajor j w hw))

theorem analyticOnNhd_mobiusLogDeriv_tail {a : ℝ} (ha : 0 < a) (N : ℕ)
    (hN : 2 ≤ (N : ℝ) * a) :
    AnalyticOnNhd ℂ (fun w => ∑' j : ℕ, mobiusLogDeriv (j+N) w) {w | a < w.re} :=
  (mobiusLogDeriv_tail_control ha N hN).2

theorem mobiusLogDeriv_tail_summable {a : ℝ} (ha : 0 < a) (N : ℕ)
    (hN : 2 ≤ (N : ℝ) * a) (w : ℂ) (hw : a < w.re) :
    Summable (fun j : ℕ => mobiusLogDeriv j w) :=
  (mobiusLogDeriv_tail_control ha N hN).1 w hw

#print axioms norm_logDeriv_riemannZeta_le
#print axioms analyticOnNhd_mobiusLogDeriv_tail
end Nightfall.PrimeZeta
