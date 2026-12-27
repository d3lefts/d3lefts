import AnnularNormalizedTerminal
namespace Nightfall.AnnularAdaptiveConstruction
open Classical
noncomputable section
variable {n : ℕ}

theorem abs_last_diff_le_error (x y : Signal n) : |abs x.2 - abs y.2| ≤ quotientError x y := by
  unfold quotientError
  apply le_min
  · exact (abs_abs_sub_abs_le_abs_sub _ _).trans (last_le_radius (subSignal x y))
  · have h := abs_abs_sub_abs_le_abs_sub x.2 (-y.2)
    rw [abs_neg] at h
    exact h.trans (last_le_radius (subSignal x (negSignal y)))

theorem normalized_axis_readings (R t : ℝ) : normalizedReadings R (axis (n:=n) t) = (0,0) := by
  apply Prod.ext
  · simp [normalizedReadings,axis_readings]
  · funext i
    change (dotSignal (unitRow R i (readings R (axis t)).1) (axis t))^2 = 0
    rw [unitRow,dot_scale,secondRow_amplitude]
    simp [amplitude,axis,magnitudes]

/-- Sharpness for this explicit normalized sensing design, for every
arbitrary decoder (not a lower bound over all continuous designs). -/
theorem annular_normalized_design_sharp (r R : ℝ) (hr : 0 ≤ r) (hR : r < R)
    (g : ((Fin n → ℝ) × (Fin n → ℝ)) → Signal n) :
    ∃ x : Signal n, annulus r R x ∧ (R-r)/2 ≤ quotientError x (g (normalizedReadings R x)) := by
  let y := g (0,0)
  have ha : annulus r R (axis (n:=n) r) := by
    unfold annulus; rw [radius_axis,abs_of_nonneg hr]; exact ⟨le_rfl,hR.le⟩
  have hb : annulus r R (axis (n:=n) R) := by
    unfold annulus; rw [radius_axis,abs_of_nonneg (hr.trans hR.le)]; exact ⟨hR.le,le_rfl⟩
  have hl := abs_last_diff_le_error (axis (n:=n) r) y
  have hu := abs_last_diff_le_error (axis (n:=n) R) y
  change |abs r - abs y.2| ≤ _ at hl
  change |abs R - abs y.2| ≤ _ at hu
  rw [abs_of_nonneg hr] at hl
  rw [abs_of_nonneg (hr.trans hR.le)] at hu
  by_cases h : abs y.2 ≤ (R+r)/2
  · refine ⟨axis R,hb,?_⟩
    rw [normalized_axis_readings]
    exact (show (R-r)/2 ≤ |R-abs y.2| by rw [abs_of_nonneg (by linarith)]; linarith).trans hu
  · refine ⟨axis r,ha,?_⟩
    rw [normalized_axis_readings]
    exact (show (R-r)/2 ≤ |r-abs y.2| by rw [abs_of_nonpos (by linarith [lt_of_not_ge h])]; linarith [lt_of_not_ge h]).trans hl

#print axioms annular_normalized_design_sharp
end
end Nightfall.AnnularAdaptiveConstruction
