import GESlowLeakGridRoundedNodes

namespace Nightfall.GEv6.InjectionLaw

theorem grid_absolute_raw_gap (D i j : ℝ) (hD : 0 < D) (hi : 0 < i) (hj : 0 < j) :
    |gridRawKey D i - gridRawKey D j| =
      (D^3*|i^2 - j^2|)/(2*i^2*j^2) := by
  have e : gridRawKey D i - gridRawKey D j =
      (D^3*(j^2-i^2))/(2*i^2*j^2) := by
    unfold gridRawKey
    field_simp [hi.ne',hj.ne'] <;> ring
  rw [e,abs_div,abs_mul,abs_of_pos (show 0 < D^3 by positivity),
    abs_of_pos (show 0 < 2*i^2*j^2 by positivity),abs_sub_comm (j^2) (i^2)]

theorem grid_raw_ratio_and_domain (D i j : ℝ) (hD : 0 < D) (hi : 0 < i) (hj : 0 < j)
    (hgap : 0 < |gridRawKey D i - gridRawKey D j| - 1) :
    0 < |i^2 - j^2| * D^3-2*i^2*j^2 ∧
    gridRawKey D i / (|gridRawKey D i - gridRawKey D j| - 1) =
      (j^2*D^3)/(|i^2 - j^2| * D^3-2*i^2*j^2) := by
  have hden : 0 < 2*i^2*j^2 := by positivity
  have hgap' : |gridRawKey D i - gridRawKey D j| - 1 =
      (|i^2 - j^2| * D^3-2*i^2*j^2)/(2*i^2*j^2) := by
    rw [grid_absolute_raw_gap D i j hD hi hj]
    field_simp [hi.ne',hj.ne'] <;> ring
  have hpos : 0 < |i^2 - j^2| * D^3-2*i^2*j^2 := by
    rw [hgap'] at hgap
    exact (div_pos_iff_of_pos_right hden).mp hgap
  refine ⟨hpos,?_⟩
  rw [hgap',gridRawKey]
  field_simp [hi.ne',hj.ne',hpos.ne'] <;> ring

end Nightfall.GEv6.InjectionLaw
