import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Complex
open scoped Topology
namespace Nightfall.PrimeZeta

/-- First-order Taylor subtraction in the small parameter x = 1/p.
The bound is uniform on a disk in the complex exponent. -/
theorem norm_shift_sublinear {s x : ℂ} {B : ℝ}
    (hB : ‖s‖ ≤ B) (hx : ‖x‖ ≤ 1 / 2) :
    ‖exp (s * (-log (1 - x))) - 1 - s * x‖ ≤
      (4 * B ^ 2 * Real.exp B + B) * ‖x‖ ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hx' : ‖-x‖ < 1 := by rw [norm_neg]; linarith
  have hL : ‖-log (1 - x)‖ ≤ 2 * ‖x‖ := by
    rw [norm_neg, sub_eq_add_neg]
    have h := norm_log_one_add_half_le_self (z := -x) ((by simpa only [norm_neg] using hx))
    rw [norm_neg] at h
    linarith [norm_nonneg x]
  have hLerr : ‖-log (1 - x) - x‖ ≤ ‖x‖ ^ 2 := by
    have h := norm_log_one_add_sub_self_le hx'
    simp only [norm_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
    have heq : -log (1 - x) - x = -(log (1 - x) + x) := by ring
    rw [heq, norm_neg]
    calc
      _ ≤ ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ / 2 := h
      _ ≤ ‖x‖ ^ 2 := by
        have hi : (1 - ‖x‖)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖x‖) (by norm_num : 0 < (2:ℝ))]
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖x‖)]
  let z := s * (-log (1 - x))
  have hz : ‖z‖ ≤ 2 * B * ‖x‖ := by
    change ‖s * (-log (1 - x))‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ B * (2 * ‖x‖) := mul_le_mul hB hL (norm_nonneg _) hB0
      _ = _ := by ring
  have hzB : ‖z‖ ≤ B := hz.trans (by nlinarith [mul_nonneg hB0 (show 0 ≤ 1 - 2 * ‖x‖ by linarith)])
  have hexp : ‖exp z - 1 - z‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ := by
    convert norm_exp_sub_sum_le_norm_mul_exp z 2 using 1
    norm_num [Finset.sum_range_succ, sub_sub]
  have hsq : ‖z‖ ^ 2 ≤ (2 * B * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hcoeff : ‖s * (-log (1 - x) - x)‖ ≤ B * ‖x‖ ^ 2 := by
    rw [norm_mul]
    exact mul_le_mul hB hLerr (norm_nonneg _) hB0
  have hsplit : exp z - 1 - s * x = (exp z - 1 - z) + s * (-log (1 - x) - x) := by
    dsimp [z]
    ring
  change ‖exp z - 1 - s * x‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ‖exp z - 1 - z‖ + ‖s * (-log (1 - x) - x)‖ := norm_add_le ..
    _ ≤ ((2 * B * ‖x‖) ^ 2 * Real.exp B) + B * ‖x‖ ^ 2 :=
      add_le_add (hexp.trans (mul_le_mul hsq (Real.exp_le_exp.mpr hzB) (by positivity) (sq_nonneg _))) hcoeff
    _ = _ := by ring

/-- The original prime Dirichlet sum, with its intended domain Re(s)>1. -/
noncomputable def primeSeries (s : ℂ) : ℂ :=
  ∑' p : {n : ℕ // n.Prime}, (p.val : ℂ) ^ (-s)

/-- The literal shifted series, with its intended initial domain Re(s)>0. -/
noncomputable def shiftedPrimeSeries (s : ℂ) : ℂ :=
  ∑' p : {n : ℕ // n.Prime}, (((p.val : ℂ) - 1) ^ (-s) - (p.val : ℂ) ^ (-s))

noncomputable def shiftRemainder (p : ℕ) (s : ℂ) : ℂ :=
  (p : ℂ) ^ (-s) *
    (exp (s * (-log (1 - (p : ℂ)⁻¹))) - 1 - s * (p : ℂ)⁻¹)

#print axioms norm_shift_sublinear
end Nightfall.PrimeZeta
