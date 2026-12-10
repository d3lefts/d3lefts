import GESlowLeakGridHarmonicLog
import GESlowLeakGridPerturbation

namespace Nightfall.GEv6.InjectionLaw
open Finset

theorem grid_small_sector_parameter (D i : ℝ) (hD : 0 < D) (hi : 0 ≤ i) (h : i ≤ 2*D/3) :
    2*i^2/(D*(D+i)) ≤ 8/15 := by
  apply (div_le_iff₀ (mul_pos hD (by positivity))).2
  have h1 := mul_nonneg hi (show 0 ≤ 2*D-3*i by linarith)
  have h2 := mul_nonneg hD.le (show 0 ≤ 2*D-3*i by linarith)
  nlinarith

theorem grid_lower_sector_log (D i : ℝ) (hD : 64 ≤ D) (hi : 0 < i) (his : i ≤ 2*D/3)
    (s : Finset ℕ) (hj : ∀ j ∈ s, 0 < (j:ℝ) ∧ (j:ℝ) ≤ D ∧ 1 ≤ |i - (j:ℝ)|)
    (hh : ∑ j ∈ s, (1:ℝ) / |i - (j:ℝ)| ≤ 2*(1+Real.log D)) :
    Real.log (∏ j ∈ s, (1-gridPerturbation D i j)⁻¹) ≤ i^2/(D+i) := by
  have hDp : 0 < D := by linarith
  let a := 2*i^2/(D*(D+i))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have haU : a ≤ 8/15 := grid_small_sector_parameter D i hDp hi.le his
  have hterm (j : ℕ) (hs : j ∈ s) :
      0 ≤ gridPerturbation D i j ∧ gridPerturbation D i j ≤ a*(1 / |i - (j:ℝ)|) := by
    obtain ⟨hj0,hjD,hjdist⟩ := hj j hs
    have hne : i ≠ (j:ℝ) := by
      intro h
      rw [h,sub_self,abs_zero] at hjdist
      norm_num at hjdist
    have hq := grid_perturbation_le_harmonic D i j hDp hi hj0 hne hjD
    have eq : i+D=D+i := add_comm _ _
    rw [eq] at hq
    refine ⟨?_,?_⟩
    · unfold gridPerturbation
      positivity
    · simpa [a,div_eq_mul_inv] using hq
  have hb (j : ℕ) (hs : j ∈ s) : gridPerturbation D i j ≤ 8/15 := by
    have hjdist := (hj j hs).2.2
    have hinv : (1:ℝ) / |i - (j:ℝ)| ≤ 1 :=
      (div_le_iff₀ (by linarith)).2 (by linarith)
    exact (hterm j hs).2.trans ((mul_le_mul_of_nonneg_left hinv ha).trans
      (by simpa only [mul_one] using haU))
  have hpos (j : ℕ) (hs : j ∈ s) : 0 < 1-gridPerturbation D i j := by
    linarith [hb j hs]
  rw [Real.log_prod (fun j hj' => (inv_pos.mpr (hpos j hj')).ne')]
  calc
    _ ≤ ∑ j ∈ s, ((15/7:ℝ)*a)*((1:ℝ) / |i - (j:ℝ)|) := by
      apply sum_le_sum
      intro j hs
      have h := grid_small_log_factor (gridPerturbation D i j) (hterm j hs).1 (hb j hs)
      exact h.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hterm j hs).2 (by norm_num))
    _ ≤ ((15/7:ℝ)*a)*(2*(1+Real.log D)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ _ := by
      have hc := (rounded_grid_log_cutoff D hD).2
      unfold a
      have hf : ((15/7:ℝ)*(2*i^2/(D*(D+i))))*(2*(1+Real.log D)) =
          ((60/7:ℝ)*(1+Real.log D)/D)*(i^2/(D+i)) := by
        field_simp [hDp.ne', show (D+i) ≠ 0 by positivity]
        <;> ring
      rw [hf]
      have hlo : ((60/7:ℝ)*(1+Real.log D))/D ≤ 1 :=
        (div_le_iff₀ hDp).mpr (by simpa using hc)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hlo
        (show 0 ≤ i^2/(D+i) by positivity)

end Nightfall.GEv6.InjectionLaw
