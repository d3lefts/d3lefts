import GESlowLeakGridHarmonicLog

namespace Nightfall.GEv6.InjectionLaw
open Finset

theorem real_odd_range_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, (2*(k:ℝ)+1) = (n:ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ,ih,Nat.cast_succ]
      ring

/-- The exact product measuring the unrounded coefficient loss is
bounded below via its paired rising and falling factorial factors. -/
theorem grid_factorial_ratio_log_lower (D : ℝ) (n : ℕ)
    (hD : 0 < D) (hn : (n:ℝ) ≤ D) :
    (n:ℝ)^2/(D+(n:ℝ)) ≤
      ∑ k ∈ Finset.range n, Real.log ((D+(k:ℝ)+1)/(D-(k:ℝ))) := by
  calc
    _ = ∑ k ∈ Finset.range n, (2*(k:ℝ)+1)/(D+(n:ℝ)) := by
      rw [← Finset.sum_div,real_odd_range_sum]
    _ ≤ _ := by
      apply sum_le_sum
      intro k hk
      have hkN : k+1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hkR : (k:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hkN
      have hd : 0 < D-(k:ℝ) := by linarith
      have hp : 0 < D+(k:ℝ)+1 := by positivity
      have h := log_ratio_lower (D-(k:ℝ)) (D+(k:ℝ)+1) hd hp
      have he : 1-(D-(k:ℝ))/(D+(k:ℝ)+1) =
          (2*(k:ℝ)+1)/(D+(k:ℝ)+1) := by field_simp [hp.ne'] <;> ring
      rw [he] at h
      refine le_trans ?_ h
      exact div_le_div_of_nonneg_left (by positivity) hp (by linarith)

end Nightfall.GEv6.InjectionLaw
