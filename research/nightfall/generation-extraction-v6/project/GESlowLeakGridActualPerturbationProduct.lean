import GESlowLeakGridSideProduct
import GESlowLeakGridHarmonicSides
import GESlowLeakGridIndexedPerturbation
import GESlowLeakGridLowerSector
import GESlowLeakGridFactorialLog
import GESlowLeakGridFactorialProducts

namespace Nightfall.GEv6.InjectionLaw
open Finset
set_option maxHeartbeats 1000000

private theorem sideBound (D : ℝ) (hD : 1 ≤ D) (v : ℕ → ℝ) (n : ℕ)
    (hn : (n : ℝ) ≤ D) (hhead : 0 < n → v 0 ≤ 1 - 1/D)
    (htail : ∀ k, k+1 < n → v (k+1) ≤ 1/((k:ℝ)+2)) :
    ∏ k ∈ range n, (1-v k)⁻¹ ≤ D^2 := by
  let v' := fun k => if k < n then v k else 0
  have he : (∏ k ∈ range n, (1-v k)⁻¹) = ∏ k ∈ range n, (1-v' k)⁻¹ := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [v',Finset.mem_range.mp hk]
  rw [he]
  apply rounded_grid_side_product D hD v' n hn
  · by_cases h : 0 < n
    · simpa [v',h] using hhead h
    · have hz : 0 ≤ 1 - 1/D := by
        have hdiv : (1:ℝ)/D ≤ 1 := (div_le_iff₀ (by linarith : 0 < D)).2 (by simpa using hD)
        linarith
      simpa [v',h] using hz
  · intro k _
    by_cases h : k+1 < n
    · simpa [v',h] using htail k h
    · simp [v',h]
      positivity

def gridPerturbationProduct (d i : ℕ) : ℝ :=
  ∏ j ∈ (Icc 1 d).erase i, (1-gridPerturbation d i j)⁻¹

theorem actual_grid_perturbation_product (d i : ℕ) (hi : 1 ≤ i) (hid : i ≤ d) :
    0 < gridPerturbationProduct d i ∧ gridPerturbationProduct d i ≤ (d:ℝ)^4 := by
  have hd : 1 ≤ d := by omega
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : 0 < (d:ℝ) := by linarith
  have hgap (j : ℕ) (hj : 1 ≤ j) (hjd : j ≤ d) (hne : i ≠ j) :
      0 < 1-gridPerturbation d i j := by
    have he := (indexed_grid_perturbation_bounds d i j hi hj hid hjd hne).2.1
    have hpos : 0 < (1:ℝ)/d := by positivity
    linarith
  have hpos : 0 < gridPerturbationProduct d i := by
    apply Finset.prod_pos
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨hj0,hjd⟩ := Finset.mem_Icc.mp hj
    exact inv_pos.mpr (hgap j hj0 hjd hne.symm)
  refine ⟨hpos,?_⟩
  let vL := fun k : ℕ => gridPerturbation (d:ℝ) (i:ℝ) ((i-(k+1):ℕ):ℝ)
  let vR := fun k : ℕ => gridPerturbation (d:ℝ) (i:ℝ) ((i+(k+1):ℕ):ℝ)
  have hL (k : ℕ) (hk : k < i-1) :=
    indexed_grid_perturbation_bounds d i (i-(k+1)) hi
      (by omega) hid (by omega) (by omega)
  have hR (k : ℕ) (hk : k < d-i) :=
    indexed_grid_perturbation_bounds d i (i+(k+1)) hi
      (by omega) hid (by omega) (by omega)
  have hbL := sideBound (d:ℝ) hdR vL (i-1)
    (by exact_mod_cast (show i-1 ≤ d by omega))
    (fun h => (hL 0 h).2.1) (fun k h => by
      have hu := (hL (k+1) h).2.2
      have he : ((k+1:ℕ):ℝ)+1 = (k:ℝ)+2 := by push_cast; ring
      rw [grid_left_distance i (k+1) h,he] at hu
      exact hu)
  have hbR := sideBound (d:ℝ) hdR vR (d-i)
    (by exact_mod_cast (show d-i ≤ d by omega))
    (fun h => (hR 0 h).2.1) (fun k h => by
      have hu := (hR (k+1) h).2.2
      have he : ((k+1:ℕ):ℝ)+1 = (k:ℝ)+2 := by push_cast; ring
      rw [grid_right_distance i (k+1),he] at hu
      exact hu)
  have hRn : 0 ≤ ∏ k ∈ range (d-i), (1-vR k)⁻¹ := by
    apply Finset.prod_nonneg
    intro k hk
    have hh := Finset.mem_range.mp hk
    exact inv_nonneg.mpr (hgap (i+(k+1)) (by omega) (by omega) (by omega)).le
  unfold gridPerturbationProduct
  rw [grid_product_sides d i hi hid]
  calc
    _ ≤ (d:ℝ)^2*(d:ℝ)^2 := mul_le_mul hbL hbR hRn (sq_nonneg _)
    _ = _ := by ring

theorem actual_grid_perturbation_log (d i : ℕ) (hd : 64 ≤ d) (hi : 1 ≤ i) (hid : i ≤ d) :
    Real.log (gridPerturbationProduct d i) ≤ (i:ℝ)^2 / ((d:ℝ)+i) := by
  have hd64 : (64:ℝ) ≤ d := by exact_mod_cast hd
  have hiR : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hdp : 0 < (d:ℝ) := by linarith
  by_cases h : (i:ℝ) ≤ 2*(d:ℝ)/3
  · apply grid_lower_sector_log _ _ hd64 hiR h
    · intro j hj
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      obtain ⟨hj0,hjd⟩ := Finset.mem_Icc.mp hj
      refine ⟨by exact_mod_cast (show 0 < j by omega),by exact_mod_cast hjd,?_⟩
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hgt)
        rw [abs_of_nonpos (by linarith)]
        linarith
    · exact actual_grid_harmonic_sum d i (by omega) hi hid
  · obtain ⟨hp,hB⟩ := actual_grid_perturbation_product d i hi hid
    have hc := (rounded_grid_log_cutoff (d:ℝ) hd64).1
    have ht : 4*(d:ℝ)/15 ≤ (i:ℝ)^2 / ((d:ℝ)+i) := by
      apply (le_div_iff₀ (add_pos hdp hiR)).2
      have hbase : 0 ≤ 3*(i:ℝ)-2*(d:ℝ) := by linarith
      have hm := mul_nonneg hbase (show 0 ≤ 5*(i:ℝ)+2*(d:ℝ) by positivity)
      nlinarith
    calc
      _ ≤ Real.log ((d:ℝ)^4) := Real.log_le_log hp hB
      _ = 4*Real.log (d:ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ 4*(d:ℝ)/15 := by linarith
      _ ≤ _ := ht

end Nightfall.GEv6.InjectionLaw
