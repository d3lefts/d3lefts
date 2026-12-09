import Mathlib

namespace Nightfall.GEv6.InjectionLaw
open Finset

theorem log_ratio_sum (m : ℝ) (hm : 0 < m) (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.log ((m+(k:ℝ)+1)/(m+(k:ℝ))) =
      Real.log (m+(n:ℝ)) - Real.log m := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ,ih,Nat.cast_succ,Real.log_div (by positivity) (by positivity)]
      ring_nf

theorem rounded_grid_log_two_le : Real.log 2 ≤ (71/100 : ℝ) := by
  have hh := log_ratio_sum 16 (by norm_num) 16
  have hval : (∑ k ∈ Finset.range 16,
      Real.log (((16:ℝ)+(k:ℝ)+1)/(16+(k:ℝ)))) = Real.log 2 := by
    rw [hh, ← Real.log_div (by positivity) (by positivity)]
    norm_num
  rw [← hval]
  calc
    _ ≤ ∑ k ∈ Finset.range 16, 1/((16:ℝ)+(k:ℝ)) := by
      apply sum_le_sum
      intro i hi
      have hp : (0:ℝ) < 16+(i:ℝ) := by positivity
      have h := Real.log_le_sub_one_of_pos
        (show (0:ℝ) < (16+(i:ℝ)+1)/(16+(i:ℝ)) by positivity)
      have he : (16+(i:ℝ)+1)/(16+(i:ℝ))-1 = 1/(16+(i:ℝ)) := by
        field_simp [hp.ne'] <;> ring
      linarith
    _ ≤ (71/100 : ℝ) := by norm_num [Finset.sum_range_succ]

theorem rounded_grid_log_cutoff (D : ℝ) (hD : 64 ≤ D) :
    Real.log D ≤ D/15 ∧ (60/7:ℝ)*(1+Real.log D) ≤ D := by
  have hp : 0 < D := by linarith
  have hr := Real.log_le_sub_one_of_pos (show 0 < D/64 by positivity)
  have h64 : Real.log (64:ℝ) ≤ 6*(71/100:ℝ) := by
    rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow]
    linarith [rounded_grid_log_two_le]
  rw [Real.log_div hp.ne' (by norm_num)] at hr
  constructor <;> linarith

end Nightfall.GEv6.InjectionLaw
