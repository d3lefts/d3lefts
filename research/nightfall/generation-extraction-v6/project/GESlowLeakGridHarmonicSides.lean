import GESlowLeakGridSideReindex
import GESlowLeakGridHarmonicLog

namespace Nightfall.GEv6.InjectionLaw
open Finset

theorem grid_left_distance (i k : ℕ) (hk : k < i-1) :
    |(i:ℝ) - ((i-(k+1):ℕ):ℝ)| = (k:ℝ)+1 := by
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have he : (i:ℝ)-((i:ℝ)-((k:ℝ)+1)) = (k:ℝ)+1 := by ring
  rw [he,abs_of_nonneg (by positivity)]

theorem grid_right_distance (i k : ℕ) :
    |(i:ℝ) - ((i+(k+1):ℕ):ℝ)| = (k:ℝ)+1 := by
  push_cast
  have he : (i:ℝ)-((i:ℝ)+((k:ℝ)+1)) = -((k:ℝ)+1) := by ring
  rw [he,abs_neg,abs_of_nonneg (by positivity)]

theorem actual_grid_harmonic_sum (d i : ℕ) (hd : 1 ≤ d) (hi : 1 ≤ i) (hid : i ≤ d) :
    ∑ j ∈ (Icc 1 d).erase i, (1:ℝ) / |(i:ℝ)-(j:ℝ)| ≤ 2*(1+Real.log (d:ℝ)) := by
  rw [grid_sum_sides d i hi hid]
  have hleft : (∑ k ∈ range (i-1), (1:ℝ) / |(i:ℝ)-((i-(k+1):ℕ):ℝ)|) =
      ∑ k ∈ range (i-1), (1:ℝ)/((k:ℝ)+1) := by
    apply sum_congr rfl
    intro k hk
    rw [grid_left_distance i k (mem_range.mp hk)]
  have hright : (∑ k ∈ range (d-i), (1:ℝ) / |(i:ℝ)-((i+(k+1):ℕ):ℝ)|) =
      ∑ k ∈ range (d-i), (1:ℝ)/((k:ℝ)+1) := by
    apply sum_congr rfl
    intro k hk
    rw [grid_right_distance]
  rw [hleft,hright]
  have hl := rounded_grid_harmonic_upper (i-1) (d:ℝ) (by exact_mod_cast hd)
    (by exact_mod_cast (show i-1 ≤ d by omega))
  have hr := rounded_grid_harmonic_upper (d-i) (d:ℝ) (by exact_mod_cast hd)
    (by exact_mod_cast (Nat.sub_le _ _))
  linarith

end Nightfall.GEv6.InjectionLaw
