import GESlowLeakGridUnperturbedCoefficient
import GESlowLeakGridFactorialLog
import GESlowLeakGridFiniteCoefficient
import GESlowLeakGridIndexedPerturbation

namespace Nightfall.GEv6.InjectionLaw
open Finset
set_option maxHeartbeats 1200000

noncomputable def gridFactorialRatio (d i : ℕ) : ℝ :=
  (((d-i).factorial:ℝ)*((d+i).factorial:ℝ))/(d.factorial:ℝ)^2

theorem grid_factorial_ratio_pos (d i : ℕ) : 0 < gridFactorialRatio d i := by
  unfold gridFactorialRatio
  have h₁ : 0 < ((d-i).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (d-i)
  have h₂ : 0 < ((d+i).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (d+i)
  have h₃ : 0 < (d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos d
  positivity

theorem grid_factorial_ratio_log (d i : ℕ) (hi : 1 ≤ i) (hid : i ≤ d) :
    (i:ℝ)^2 / ((d:ℝ)+i) ≤ Real.log (gridFactorialRatio d i) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hiR : (i:ℝ) ≤ d := by exact_mod_cast hid
  rw [gridFactorialRatio,← grid_factorial_ratio_product d i hid,Real.log_prod]
  · exact grid_factorial_ratio_log_lower d i hd hiR
  · intro k hk
    have hkR : (k:ℝ) < i := by exact_mod_cast Finset.mem_range.mp hk
    exact (div_pos (by positivity) (sub_pos.mpr (hkR.trans_le hiR))).ne'

theorem grid_unperturbed_product_eq (d i : ℕ) (hi : 1 ≤ i) (hid : i ≤ d) :
    (∏ j ∈ (Icc 1 d).erase i, (j:ℝ)^2 / |(i:ℝ)^2 - (j:ℝ)^2|) =
      2 / gridFactorialRatio d i := by
  let s := (Icc 1 d).erase i
  have hiR : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  obtain ⟨hA,hB,hC⟩ := grid_unperturbed_products d i hi hid
  change (∏ j ∈ s, (j:ℝ)) * (i:ℝ) = (d.factorial:ℝ) at hA
  change (∏ j ∈ s, |(i:ℝ)-(j:ℝ)|) = ((i-1).factorial:ℝ) * (d-i).factorial at hB
  change (∏ j ∈ s, ((i:ℝ)+(j:ℝ))) * (2*(i:ℝ)) * (i.factorial:ℝ) = ((i+d).factorial:ℝ) at hC
  have hf (n : ℕ) : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hiF : (i.factorial:ℝ) = (i:ℝ)*((i-1).factorial:ℝ) := by
    conv_lhs => rw [show i = (i-1)+1 by omega, Nat.factorial_succ, Nat.cast_mul]
    rw [show i-1+1=i by omega]
  have hAe : (∏ j ∈ s, (j:ℝ)) = (d.factorial:ℝ)/(i:ℝ) := (eq_div_iff hiR.ne').2 hA
  have hCe : (∏ j ∈ s, ((i:ℝ)+(j:ℝ))) = ((i+d).factorial:ℝ)/(2*(i:ℝ)*(i.factorial:ℝ)) := by
    apply (eq_div_iff (show 2*(i:ℝ)*(i.factorial:ℝ) ≠ 0 by positivity)).2
    simpa only [mul_assoc] using hC
  have hfact : ∀ j ∈ s, |(i:ℝ)^2-(j:ℝ)^2| = |(i:ℝ)-(j:ℝ)|*((i:ℝ)+(j:ℝ)) := by
    intro j hj
    rw [show (i:ℝ)^2-(j:ℝ)^2 = ((i:ℝ)-(j:ℝ))*((i:ℝ)+(j:ℝ)) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+(j:ℝ))]
  change (∏ j ∈ s, (j:ℝ)^2 / |(i:ℝ)^2 - (j:ℝ)^2|) = _
  simp_rw [Finset.prod_div_distrib]
  rw [show (∏ j ∈ s, (j:ℝ)^2) = (∏ j ∈ s, (j:ℝ))^2 by
    simp only [pow_two,Finset.prod_mul_distrib]]
  rw [show (∏ j ∈ s, |(i:ℝ)^2-(j:ℝ)^2|) =
      (∏ j ∈ s, |(i:ℝ)-(j:ℝ)|)*(∏ j ∈ s, ((i:ℝ)+(j:ℝ))) by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hfact]
  rw [hAe,hB,hCe,hiF,gridFactorialRatio,add_comm i d]
  field_simp [hiR.ne', (hf d).ne', (hf (d-i)).ne', (hf (d+i)).ne', (hf (i-1)).ne']
  <;> ring

theorem grid_raw_factor_decompose (d i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hiD : i ≤ d) (hjD : j ≤ d) (hne : i ≠ j) :
    gridRawFactor d i j =
      ((j:ℝ)^2 / |(i:ℝ)^2-(j:ℝ)^2|) * (1-gridPerturbation d i j)⁻¹ := by
  have hiR : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hjR : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hneR : (i:ℝ) ≠ (j:ℝ) := by exact_mod_cast hne
  have habs : |(i:ℝ)^2-(j:ℝ)^2| ≠ 0 := by
    apply abs_ne_zero.mpr
    intro he
    have hprod : ((i:ℝ)-(j:ℝ))*((i:ℝ)+(j:ℝ)) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with hz|hz
    · exact hneR (sub_eq_zero.mp hz)
    · linarith
  have hp := (indexed_grid_perturbation_bounds d i j hi hj hiD hjD hne).2.1
  have hpos : 0 < 1-gridPerturbation d i j := by
    have hd' : 0 < 1/(d:ℝ) := by positivity
    linarith
  have he : |(i:ℝ)^2-(j:ℝ)^2|*(d:ℝ)^3-2*(i:ℝ)^2*(j:ℝ)^2 =
      (|(i:ℝ)^2-(j:ℝ)^2|*(d:ℝ)^3)*(1-gridPerturbation d i j) := by
    unfold gridPerturbation
    field_simp [habs,hd.ne'] <;> ring
  unfold gridRawFactor
  rw [he]
  field_simp [habs,hd.ne',hpos.ne'] <;> ring

end Nightfall.GEv6.InjectionLaw
