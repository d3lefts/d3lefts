import GESlowLeakGridPerturbation

namespace Nightfall.GEv6.InjectionLaw

theorem grid_perturbation_symm (D i j : ℝ) :
    gridPerturbation D i j = gridPerturbation D j i := by
  unfold gridPerturbation
  rw [abs_sub_comm (i^2) (j^2)]
  ring

theorem indexed_grid_perturbation_bounds (d i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hid : i ≤ d) (hjd : j ≤ d) (hne : i ≠ j) :
    0 ≤ gridPerturbation d i j ∧ gridPerturbation d i j ≤ 1 - 1 / (d : ℝ) ∧
    gridPerturbation d i j ≤ 1 / abs ((i : ℝ) - (j : ℝ)) := by
  have hiR : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hjR : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hdR : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hiD : (i:ℝ) ≤ (d:ℝ) := by exact_mod_cast hid
  have hjD : (j:ℝ) ≤ (d:ℝ) := by exact_mod_cast hjd
  have hneR : (i:ℝ) ≠ (j:ℝ) := by exact_mod_cast hne
  have hraw : 0 ≤ gridPerturbation d i j := by unfold gridPerturbation; positivity
  have hb : gridPerturbation d i j ≤ 1 - 1 / (d : ℝ) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact grid_perturbation_le_one_sub_inv _ _ _ hiR
        (by exact_mod_cast (Nat.succ_le_of_lt h)) hjD
    · rw [grid_perturbation_symm]
      exact grid_perturbation_le_one_sub_inv _ _ _ hjR
        (by exact_mod_cast (Nat.succ_le_of_lt h)) hiD
  refine ⟨hraw,hb,?_⟩
  have hu := grid_perturbation_le_harmonic (d:ℝ) (i:ℝ) (j:ℝ) hdR hiR hjR hneR hjD
  refine hu.trans (div_le_div_of_nonneg_right ?_ (abs_nonneg _))
  apply (div_le_iff₀ (mul_pos hdR (by positivity))).2
  have hh := mul_nonneg (sub_nonneg.mpr hiD) (show 0 ≤ (d:ℝ)+2*(i:ℝ) by positivity)
  nlinarith

end Nightfall.GEv6.InjectionLaw
