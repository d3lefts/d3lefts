import GESlowLeakGridRoundedNodes

namespace Nightfall.GEv6.InjectionLaw

theorem reciprocal_node_factor (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    s⁻¹ / |r⁻¹ - s⁻¹| = r / |r - s| := by
  have hh : r⁻¹-s⁻¹ = (s-r)/(r*s) := by
    field_simp [hr.ne',hs.ne'] <;> ring
  rw [hh,abs_div,abs_of_pos (mul_pos hr hs),abs_sub_comm s r]
  have hne' : |r - s| ≠ 0 := (abs_pos.mpr (sub_ne_zero.mpr hne)).ne'
  field_simp [hr.ne',hs.ne',hne']
  <;> ring

theorem grid_rawKey_nonneg (D i : ℝ) (hD : 0 ≤ D) :
    0 ≤ gridRawKey D i := by
  unfold gridRawKey
  positivity

theorem rounded_factor_bound (D i j : ℝ) (hD : 2 ≤ D) (hi : 0 < i) (hj : 0 < j)
    (hiD : i ≤ D) (hjD : j ≤ D) (hstep : i + 1 ≤ j ∨ j + 1 ≤ i) :
    (gridRoundedKey D i : ℝ) /
        |(gridRoundedKey D i : ℝ) - (gridRoundedKey D j : ℝ)| ≤
      gridRawKey D i / (|gridRawKey D i - gridRawKey D j| - 1) := by
  have hD0 : 0 ≤ D := by linarith
  have hnum : (gridRoundedKey D i : ℝ) ≤ gridRawKey D i :=
    Nat.floor_le (grid_rawKey_nonneg D i hD0)
  have hgap : 0 < |gridRawKey D i - gridRawKey D j| - 1 ∧
      |gridRawKey D i - gridRawKey D j| - 1 ≤
        |(gridRoundedKey D i : ℝ)-(gridRoundedKey D j : ℝ)| := by
    rcases hstep with hij | hji
    · obtain ⟨hh,hle⟩ := grid_rounded_gap_lower D i j hi hij hjD
      rw [abs_of_pos (show 0 < gridRawKey D i - gridRawKey D j by linarith),
        abs_of_pos (show 0 < (gridRoundedKey D i : ℝ)-(gridRoundedKey D j : ℝ) by linarith)]
      exact ⟨hh,hle⟩
    · obtain ⟨hh,hle⟩ := grid_rounded_gap_lower D j i hj hji hiD
      rw [abs_sub_comm (gridRawKey D i),abs_sub_comm (gridRoundedKey D i : ℝ),
        abs_of_pos (show 0 < gridRawKey D j - gridRawKey D i by linarith),
        abs_of_pos (show 0 < (gridRoundedKey D j : ℝ)-(gridRoundedKey D i : ℝ) by linarith)]
      exact ⟨hh,hle⟩
  calc
    _ ≤ gridRawKey D i / |(gridRoundedKey D i : ℝ)-(gridRoundedKey D j : ℝ)| :=
      div_le_div_of_nonneg_right hnum (abs_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left (grid_rawKey_nonneg D i hD0) hgap.1 hgap.2

end Nightfall.GEv6.InjectionLaw
