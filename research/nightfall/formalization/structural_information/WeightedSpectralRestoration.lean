import Mathlib

/-! Weighted spectral restoration: incremental kernel targets.
This file proves weighted Fourier aggregation, the exceptional repair
arithmetic and bounded-loss transfer. It does not assert the unformalized
affine-code simulation or polynomial interpolation theorem. -/
set_option maxHeartbeats 4000000
namespace Nightfall.WeightedRestoration
open Finset

theorem weighted_cs {ι : Type*} (F : Finset ι) (a w : ι → ℝ)
    (hw : ∀ i ∈ F, 0 < w i) :
    (∑ i ∈ F, a i)^2 ≤
      (∑ i ∈ F, 1/w i) * ∑ i ∈ F, w i*(a i)^2 := by
  classical
  have hp : ∀ i ∈ F, 0 < Real.sqrt (w i) :=
    fun i hi => Real.sqrt_pos.2 (hw i hi)
  have hprod : (∑ i ∈ F, (1 / Real.sqrt (w i)) * (Real.sqrt (w i) * a i)) =
      ∑ i ∈ F, a i := by
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [ne_of_gt (hp i hi)]
  have hleft : (∑ i ∈ F, (1 / Real.sqrt (w i))^2) = ∑ i ∈ F, 1/w i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt (hw i hi))]
  have hright : (∑ i ∈ F, (Real.sqrt (w i) * a i)^2) =
      ∑ i ∈ F, w i*(a i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (le_of_lt (hw i hi))]
  have h := Finset.sum_mul_sq_le_sq_mul_sq F
    (fun i => 1 / Real.sqrt (w i)) (fun i => Real.sqrt (w i) * a i)
  rwa [hprod, hleft, hright] at h

theorem weighted_cap {ι : Type*} (F : Finset ι) (a w : ι → ℝ)
    (hw : ∀ i ∈ F, 0 < w i) (K : ℝ) (hK : ∑ i ∈ F, 1/w i ≤ K) :
    (∑ i ∈ F, a i)^2 ≤ K * ∑ i ∈ F, w i*(a i)^2 := by
  apply (weighted_cs F a w hw).trans
  exact mul_le_mul_of_nonneg_right hK
    (Finset.sum_nonneg fun i hi => mul_nonneg (le_of_lt (hw i hi)) (sq_nonneg _))

/-- A finite collection of signed spectral fibers, with their weighted energies. -/
theorem weighted_aggregate {κ ι : Type*} (J : Finset κ) (F : κ → Finset ι)
    (a w : κ → ι → ℝ) (K : ℝ)
    (hw : ∀ j ∈ J, ∀ i ∈ F j, 0 < w j i)
    (hK : ∀ j ∈ J, ∑ i ∈ F j, 1/w j i ≤ K) :
    (∑ j ∈ J, (∑ i ∈ F j, a j i)^2) ≤
      K * ∑ j ∈ J, ∑ i ∈ F j, w j i*(a j i)^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => weighted_cap (F j) (a j) (w j) (hw j hj) K (hK j hj)

/-- Pairwise high distance forces either all supports of weight d or at most
one of weight d-1, once the fiber has at least two members. -/
theorem weight_pair (d x y : ℕ) (hx : x ≤ d) (hy : y ≤ d)
    (h : 2*d-1 ≤ x+y) : d-1 ≤ x ∧ d-1 ≤ y ∧ (x=d ∨ y=d) := by
  omega

/-- The generic higher-degree three-member bound. -/
theorem high_degree_cap (d : ℝ) (hd : 4 ≤ d) :
    1/(d-1)+2/d ≤ 1 := by
  have h1 : 0 < d-1 := by linarith
  have h2 : 0 < d := by linarith
  have h3 : 1/(d-1) ≤ (1:ℝ)/3 := by
    apply (div_le_div_iff₀ h1 (by norm_num : (0:ℝ)<3)).2
    linarith
  have h4 : 2/d ≤ (1:ℝ)/2 := by
    apply (div_le_div_iff₀ h2 (by norm_num : (0:ℝ)<2)).2
    linarith
  linarith

/-- Enumerate all possible cubic clean weight patterns, expressed as counts
of weight 2 and weight 3. Only (1,2) exceeds the weighted cap. -/
theorem cubic_cap (l h : ℕ) (hl : l ≤ 1) (hm : l+h ≤ 3)
    (hex : ¬ (l=1 ∧ h=2)) :
    (l:ℝ)/2+(h:ℝ)/3 ≤ 1 := by
  have hh : h ≤ 3 := by omega
  interval_cases l <;> interval_cases h <;> norm_num at *

theorem cubic_repair_cost : (2:ℕ)+3+3 ≤ 4*2 := by decide

/-- Quadratic clean pattern counts, after eliminating the mixed quadruple. -/
theorem quadratic_cap (l h : ℕ) (hl : l ≤ 1) (hm : l+h ≤ 4)
    (hex : ¬ (l=1 ∧ h=3)) :
    (l:ℝ)+(h:ℝ)/2 ≤ 2 := by
  have hh : h ≤ 4 := by omega
  interval_cases l <;> interval_cases h <;> norm_num at *

theorem quadratic_repair_cost : (2:ℝ)*(1+2+2) ≤ 5*2 := by norm_num

/-- All-degree charge for any oversized weighted fiber. Counts l,h
represent the optional d-1 support and the d supports. -/
theorem weighted_repair_cost (d l h : ℕ) (hd : 3 ≤ d) (hl : l ≤ 1)
    (hm : d ≤ l+h) (hall : l=0 → d+1 ≤ h) :
    (d-1)*l+d*h ≤ (2*d-2)*(l+h-1) := by
  have hd' : 1 ≤ d := by omega
  have hl' : l=0 ∨ l=1 := by omega
  rcases hl' with rfl | rfl
  · have hh := hall rfl
    have he : d*h ≤ (2*d-2)*(h-1) := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hh
      rw [hj]
      have ha : 2*d-2 = d+(d-2) := by omega
      have hb : d+1+j-1=d+j := by omega
      rw [ha,hb]
      have hc : 1 ≤ d-2 := by omega
      nlinarith [Nat.mul_le_mul_right (d+j) hc]
    simpa using he
  · have hh : d-1 ≤ h := by omega
    have he : 1+h-1=h := by omega
    rw [he, Nat.mul_one]
    have ha : 2*d-2=d+(d-2) := by omega
    rw [ha, Nat.add_mul]
    have hc : 1 ≤ d-2 := by omega
    have hx := Nat.mul_le_mul_right h hc
    simp only [one_mul] at hx
    omega

/-- Transfer actual finite squared risk between two weighted laws, once the
bounded low-degree discrepancy has been proved for the loss. -/
theorem finite_loss_transfer {ι : Type*} (s : Finset ι)
    (p q f t : ι → ℝ) (tau eta : ℝ)
    (hproxy : ∑ i ∈ s, q i*(f i-t i)^2 ≤ tau)
    (hdisc : |(∑ i ∈ s, p i*(f i-t i)^2) -
                 (∑ i ∈ s, q i*(f i-t i)^2)| ≤ eta) :
    ∑ i ∈ s, p i*(f i-t i)^2 ≤ tau+eta := by
  have h := (le_abs_self ((∑ i ∈ s, p i*(f i-t i)^2) -
                 (∑ i ∈ s, q i*(f i-t i)^2))).trans hdisc
  linarith

#print axioms weighted_cs
#print axioms weighted_cap
#print axioms weighted_aggregate
#print axioms weight_pair
#print axioms high_degree_cap
#print axioms cubic_cap
#print axioms cubic_repair_cost
#print axioms quadratic_cap
#print axioms quadratic_repair_cost
#print axioms weighted_repair_cost
#print axioms finite_loss_transfer
end Nightfall.WeightedRestoration
