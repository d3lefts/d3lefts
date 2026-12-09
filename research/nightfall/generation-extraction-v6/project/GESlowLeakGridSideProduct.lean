import Mathlib

namespace Nightfall.GEv6.InjectionLaw
open Finset

theorem consecutive_ratio_product (n : ℕ) :
    ∏ k ∈ Finset.range n, (((k:ℝ)+2)/((k:ℝ)+1)) = (n:ℝ)+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ,ih,Nat.cast_succ]
      have hp : (n:ℝ)+1 ≠ 0 := by positivity
      field_simp [hp]
      <;> ring

theorem rounded_grid_distant_factor_le (k : ℕ) (u : ℝ)
    (hu : u ≤ 1 / ((k:ℝ)+2)) :
    (1-u)⁻¹ ≤ ((k:ℝ)+2)/((k:ℝ)+1) := by
  have hn1 : 0 < (k:ℝ)+1 := by positivity
  have hn2 : 0 < (k:ℝ)+2 := by positivity
  have hl : ((k:ℝ)+1)/((k:ℝ)+2) ≤ 1-u := by
    have e : ((k:ℝ)+1)/((k:ℝ)+2) = 1-1/((k:ℝ)+2) := by
      field_simp [hn2.ne'] <;> ring
    rw [e]
    linarith
  have h := (inv_anti₀ (div_pos hn1 hn2)) hl
  rwa [inv_div] at h

theorem rounded_grid_side_product (D : ℝ) (hD : 1 ≤ D) (v : ℕ → ℝ) (n : ℕ)
    (hn : (n:ℝ) ≤ D) (h0 : v 0 ≤ 1-1/D)
    (hv : ∀ k ∈ Finset.range n, v (k+1) ≤ 1/((k:ℝ)+2)) :
    ∏ k ∈ Finset.range n, (1-v k)⁻¹ ≤ D^2 := by
  have hDp : 0 < D := by linarith
  cases n with
  | zero =>
      simp only [Finset.range_zero,Finset.prod_empty]
      nlinarith
  | succ n =>
      rw [Finset.prod_range_succ']
      have hp : 0 < (1:ℝ)/D := by positivity
      have h0' : 1/D ≤ 1-v 0 := by linarith
      have hb : (1-v 0)⁻¹ ≤ D := by
        have h := inv_anti₀ hp h0'
        simpa [one_div] using h
      have hprod :
          ∏ k ∈ Finset.range n, (1-v (k+1))⁻¹ ≤ (n:ℝ)+1 := by
        rw [← consecutive_ratio_product]
        apply Finset.prod_le_prod₀
        · intro k hk
          have hx := hv k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
          have hpos : (1:ℝ)/((k:ℝ)+2) < 1 := (div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) k])
          exact inv_nonneg.mpr (by linarith)
        · intro k hk
          exact rounded_grid_distant_factor_le k _ (hv k
            (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))))
      calc
        _ = (1-v 0)⁻¹ * ∏ k ∈ Finset.range n, (1-v (k+1))⁻¹ := by ac_rfl
        _ ≤ D*((n:ℝ)+1) := mul_le_mul hb hprod
          (Finset.prod_nonneg (fun k hk => by
            have hx := hv k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
            have hpos : (1:ℝ)/((k:ℝ)+2) < 1 := (div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) k])
            exact inv_nonneg.mpr (by linarith))) hDp.le
        _ ≤ D^2 := by
          rw [pow_two]
          apply mul_le_mul_of_nonneg_left _ hDp.le
          simpa only [Nat.cast_succ] using hn

end Nightfall.GEv6.InjectionLaw
