import GESlowLeakGridLogBounds

namespace Nightfall.GEv6.InjectionLaw
open Finset

theorem log_ratio_lower (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    1 - x/y ≤ Real.log (y/x) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hh : x/y = (y/x)⁻¹ := by rw [inv_div]
  rw [hh,Real.log_inv] at h
  linarith

theorem harmonic_shifted_le_log (n : ℕ) :
    ∑ k ∈ Finset.range n, 1/((k:ℝ)+2) ≤ Real.log (1+(n:ℝ)) := by
  have hs := log_ratio_sum 1 (by norm_num) n
  rw [Real.log_one,sub_zero] at hs
  rw [← hs]
  apply sum_le_sum
  intro k hk
  have h := log_ratio_lower (1+(k:ℝ)) (1+(k:ℝ)+1) (by positivity) (by positivity)
  have he : 1-(1+(k:ℝ))/(1+(k:ℝ)+1)=1/((k:ℝ)+2) := by
    field_simp <;> ring
  rwa [he] at h

theorem rounded_grid_harmonic_upper (n : ℕ) (D : ℝ) (hD : 1 ≤ D)
    (hn : (n:ℝ) ≤ D) :
    ∑ k ∈ Finset.range n, 1/((k:ℝ)+1) ≤ 1+Real.log D := by
  cases n with
  | zero =>
      simp only [Finset.range_zero,Finset.sum_empty]
      linarith [Real.log_nonneg hD]
  | succ n =>
      rw [Finset.sum_range_succ_comm]
      simp only [Nat.cast_zero,zero_add,div_one,Nat.cast_succ]
      have h := harmonic_shifted_le_log n
      have hp : 0 < (1+(n:ℝ)) := by positivity
      have hm : (1+(n:ℝ)) ≤ D := by simpa only [Nat.cast_succ,add_comm] using hn
      have hl := Real.log_le_log hp hm
      have e (k : ℕ) : (k:ℝ)+1+1 = (k:ℝ)+2 := by ring
      simp_rw [e]
      linarith

theorem grid_small_log_factor (u : ℝ) (hu : 0 ≤ u) (hb : u ≤ 8/15) :
    Real.log (1-u)⁻¹ ≤ (15/7)*u := by
  have hp : 0 < 1-u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  have he : (1-u)⁻¹-1 = u/(1-u) := by field_simp [hp.ne'] <;> ring
  rw [he] at h
  refine h.trans ((div_le_iff₀ hp).2 ?_)
  nlinarith [mul_nonneg hu (show 0 ≤ 8/15-u by linarith)]

end Nightfall.GEv6.InjectionLaw
