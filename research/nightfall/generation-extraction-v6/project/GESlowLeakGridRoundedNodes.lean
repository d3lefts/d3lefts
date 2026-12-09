import GESlowLeakGridPerturbation

namespace Nightfall.GEv6.InjectionLaw

noncomputable def gridRawKey (D i : ℝ) : ℝ := D^3/(2*i^2)
noncomputable def gridRoundedKey (D i : ℝ) : ℕ := ⌊gridRawKey D i⌋₊

theorem grid_rounded_key_pos (D i : ℝ) (hD : 2 ≤ D) (hi : 0 < i) (hiD : i ≤ D) :
    0 < gridRoundedKey D i := by
  rw [gridRoundedKey,Nat.floor_pos,gridRawKey]
  apply (le_div_iff₀ (by positivity)).2
  have hD0 : 0 ≤ D := by linarith
  have hsq : i^2 ≤ D^2 := pow_le_pow_left₀ hi.le hiD 2
  have h := mul_nonneg (show 0 ≤ D-2 by linarith) (sq_nonneg D)
  nlinarith

theorem grid_raw_gap_eq_inv (D i j : ℝ) (hD : 0 < D) (hi : 0 < i) (hj : 0 < j)
    (hij : i < j) :
    gridRawKey D i - gridRawKey D j = (gridPerturbation D i j)⁻¹ := by
  have hsq : 0 < j^2-i^2 := by nlinarith [mul_pos (sub_pos.mpr hij) (add_pos hi hj)]
  have hs : i^2-j^2 < 0 := by linarith
  unfold gridRawKey gridPerturbation
  rw [abs_of_neg hs,inv_div]
  field_simp [hD.ne',hi.ne',hj.ne']
  <;> ring

theorem grid_rounded_gap_lower (D i j : ℝ) (hi : 0 < i) (hstep : i+1 ≤ j)
    (hjD : j ≤ D) :
    0 < gridRawKey D i - gridRawKey D j - 1 ∧
    gridRawKey D i - gridRawKey D j - 1 ≤
      (gridRoundedKey D i : ℝ) - (gridRoundedKey D j : ℝ) := by
  have hj : 0 < j := by linarith
  have hD : 0 < D := hj.trans_le hjD
  have hij : i < j := by linarith
  have hu : 0 < gridPerturbation D i j := by
    unfold gridPerturbation
    have hsq : 0 < j^2-i^2 := by nlinarith [mul_pos (sub_pos.mpr hij) (add_pos hi hj)]
    have habs : 0 < |i^2-j^2| := abs_pos.mpr (by linarith)
    positivity
  have hump := grid_perturbation_le_one_sub_inv D i j hi hstep hjD
  have hu1 : gridPerturbation D i j < 1 := by
    have h : 0 < (1:ℝ)/D := by positivity
    linarith
  have hinv : 1 < (gridPerturbation D i j)⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hu).2 (by simpa using hu1)
  constructor
  · rw [grid_raw_gap_eq_inv D i j hD hi hj hij]
    linarith
  · have h1 := Nat.lt_floor_add_one (gridRawKey D i)
    have h2 := Nat.floor_le (show 0 ≤ gridRawKey D j by unfold gridRawKey; positivity)
    unfold gridRoundedKey
    linarith

theorem grid_rounded_key_descends (D i j : ℝ) (hi : 0 < i) (hstep : i+1 ≤ j)
    (hjD : j ≤ D) : gridRoundedKey D j < gridRoundedKey D i := by
  obtain ⟨h0,hle⟩ := grid_rounded_gap_lower D i j hi hstep hjD
  have hh : (gridRoundedKey D j : ℝ) < (gridRoundedKey D i : ℝ) := by linarith
  exact_mod_cast hh

end Nightfall.GEv6.InjectionLaw
