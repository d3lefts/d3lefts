import GEConcreteShadow

/-! The exact dual clipping certificates of frozen §11.6. Raw integer orbit
weights are used; the scale cancels in the final ratio. -/
namespace Nightfall.GEv6
open Finset

theorem mask_walsh_at_zero (F : Mask16 → ℝ) :
    realMaskWalsh F 0 = ∑ x, F x := by
  unfold realMaskWalsh
  apply Finset.sum_congr rfl
  intro x _
  have h : maskWalshSign x (0 : Mask16) = 1 :=
    (maskSign_symm x 0).trans (maskSign_zero x)
  rw [h,Int.cast_one,mul_one]

theorem order_four_dual_clipping (k : ℕ) (F D : Mask16 → ℝ) (a z : ℝ)
    (hF : ∀ x, 0 ≤ F x) (hD : ∀ x, 0 ≤ D x)
    (hsupp : ∀ s ∈ bvRankBall pureBV k, D s = 0)
    (hfhat : ∀ s, s ∉ bvRankBall pureBV k → realMaskWalsh F s ≤ 0)
    (hz : realMaskWalsh D 0 = z)
    (hdhat : ∀ x, x ≠ 0 → -a ≤ realMaskWalsh D x) :
    F 0 * (a+z) ≤ a * realMaskWalsh F 0 := by
  classical
  have ht : (∑ s, realMaskWalsh F s * D s) ≤ 0 := by
    apply Finset.sum_nonpos
    intro s _
    by_cases h : s ∈ bvRankBall pureBV k
    · rw [hsupp s h,mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hfhat s h) (hD s)
  have hp : (∑ s, realMaskWalsh F s * D s) = ∑ x, F x * realMaskWalsh D x := by
    unfold realMaskWalsh
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro s _
    rw [maskSign_symm x s]
    ring
  let v : Mask16 → ℝ := fun x => if x = 0 then F 0*(a+z) else 0
  have hsum : (∑ x, v x) = F 0*(a+z) := by simp [v]
  have hpt (x : Mask16) : -a * F x + v x ≤ F x * realMaskWalsh D x := by
    by_cases hx : x = 0
    · subst x
      rw [hz]
      simp only [v,if_pos rfl]
      exact le_of_eq (by ring)
    · have he := mul_le_mul_of_nonneg_left (hdhat x hx) (hF x)
      have hv : v x = 0 := by simp only [v, if_neg hx]
      rw [hv, add_zero, mul_comm (-a) (F x)]
      exact he
  have hlt := Finset.sum_le_sum (s := (Finset.univ : Finset Mask16)) (fun x _ => hpt x)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hsum,← mask_walsh_at_zero] at hlt
  rw [hp] at ht
  linarith only [hlt,ht]

private theorem dual3_nonneg (j : Fin 30) : 0 ≤ walshCertWeight 2 j.val := by
  fin_cases j <;> decide
private theorem dual4_nonneg (j : Fin 30) : 0 ≤ walshCertWeight 3 j.val := by
  fin_cases j <;> decide
private theorem dual3_support (j : Fin 30) : orbitRank j.val ≤ 3 → walshCertWeight 2 j.val = 0 := by
  fin_cases j <;> decide
private theorem dual4_support (j : Fin 30) : orbitRank j.val ≤ 4 → walshCertWeight 3 j.val = 0 := by
  fin_cases j <;> decide
private theorem dual3_clipped (j : Fin 30) : j.val ≠ 0 → -(7776 : ℤ) ≤ walshCertExpected 2 j.val := by
  fin_cases j <;> decide
private theorem dual4_clipped (j : Fin 30) : j.val ≠ 0 → -(53136 : ℤ) ≤ walshCertExpected 3 j.val := by
  fin_cases j <;> decide

private theorem nonzero_orbit_index (x : Mask16) (h : x ≠ 0) : orbitIndex x ≠ 0 := by
  intro e
  apply h
  apply maskRank_zero
  unfold maskRank
  rw [e]
  decide

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 10000 in
theorem manuscript_collision3_certificate_optimal (F : Mask16 → ℝ) (hF : ∀ x, 0 ≤ F x)
    (hF0 : 0 < F 0)
    (hfhat : ∀ s, s ∉ bvRankBall pureBV 3 → realMaskWalsh F s ≤ 0) :
    1/512 ≤ realMaskWalsh F 0 / (65536 * F 0) := by
  let D : Mask16 → ℝ := fun x => (maskCertificate 2 x : ℝ)
  have hd (x : Mask16) : 0 ≤ D x := by
    change (0 : ℝ) ≤ (walshCertWeight 2 (orbitIndex x) : ℝ)
    exact_mod_cast dual3_nonneg ⟨orbitIndex x,orbit_index_bound x⟩
  have hs (x : Mask16) (hx : x ∈ bvRankBall pureBV 3) : D x = 0 := by
    rw [order_four_rank_realization 3 x] at hx
    change orbitRank (orbitIndex x) ≤ 3 at hx
    change (walshCertWeight 2 (orbitIndex x) : ℝ) = 0
    exact_mod_cast dual3_support ⟨orbitIndex x,orbit_index_bound x⟩ hx
  have hz : realMaskWalsh D 0 = 987552 := by
    rw [show realMaskWalsh D 0 = _ from real_mask_walsh_int_cast 2 0]
    norm_num [walshCertExpected,show orbitIndex (0:Mask16)=0 by decide]
  have hl (x : Mask16) (hx : x ≠ 0) : -7776 ≤ realMaskWalsh D x := by
    rw [show realMaskWalsh D x = _ from real_mask_walsh_int_cast 2 x]
    exact_mod_cast dual3_clipped ⟨orbitIndex x,orbit_index_bound x⟩ (nonzero_orbit_index x hx)
  have hp := order_four_dual_clipping 3 F D 7776 987552 hF hd hs hfhat hz hl
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 65536 * F 0)).mpr
  linarith only [hp]

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 10000 in
theorem manuscript_collision4_certificate_optimal (F : Mask16 → ℝ) (hF : ∀ x, 0 ≤ F x)
    (hF0 : 0 < F 0)
    (hfhat : ∀ s, s ∉ bvRankBall pureBV 4 → realMaskWalsh F s ≤ 0) :
    5/41984 ≤ realMaskWalsh F 0 / (65536 * F 0) := by
  let D : Mask16 → ℝ := fun x => (maskCertificate 3 x : ℝ)
  have hd (x : Mask16) : 0 ≤ D x := by
    change (0 : ℝ) ≤ (walshCertWeight 3 (orbitIndex x) : ℝ)
    exact_mod_cast dual4_nonneg ⟨orbitIndex x,orbit_index_bound x⟩
  have hs (x : Mask16) (hx : x ∈ bvRankBall pureBV 4) : D x = 0 := by
    rw [order_four_rank_realization 4 x] at hx
    change orbitRank (orbitIndex x) ≤ 4 at hx
    change (walshCertWeight 3 (orbitIndex x) : ℝ) = 0
    exact_mod_cast dual4_support ⟨orbitIndex x,orbit_index_bound x⟩ hx
  have hz : realMaskWalsh D 0 = 361584 := by
    rw [show realMaskWalsh D 0 = _ from real_mask_walsh_int_cast 3 0]
    norm_num [walshCertExpected,show orbitIndex (0:Mask16)=0 by decide]
  have hl (x : Mask16) (hx : x ≠ 0) : -53136 ≤ realMaskWalsh D x := by
    rw [show realMaskWalsh D x = _ from real_mask_walsh_int_cast 3 x]
    exact_mod_cast dual4_clipped ⟨orbitIndex x,orbit_index_bound x⟩ (nonzero_orbit_index x hx)
  have hp := order_four_dual_clipping 4 F D 53136 361584 hF hd hs hfhat hz hl
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 65536 * F 0)).mpr
  linarith only [hp]


/-- Feasible objective values for the autocorrelation certificate program.
This is a set of certificate objectives, not a set of collision probabilities
of feasible hidden laws. -/
def collisionCertificateValues (k : ℕ) : Set ℝ :=
  {r | ∃ F : Mask16 → ℝ, (∀ x, 0 ≤ F x) ∧ 0 < F 0 ∧
    (∀ s, s ∉ bvRankBall pureBV k → realMaskWalsh F s ≤ 0) ∧
    realMaskWalsh F 0 / (65536 * F 0) = r}

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 10000 in
theorem manuscript_collision3_certificate_minimum :
    IsLeast (collisionCertificateValues 3) (1/512 : ℝ) := by
  constructor
  · let F : Mask16 → ℝ := fun x => (maskCertificate 0 x : ℝ)
    have hF (x : Mask16) : 0 ≤ F x := by
      change (0 : ℝ) ≤ (walshCertWeight 0 (orbitIndex x) : ℝ)
      exact_mod_cast primal3_weight_nonnegative ⟨orbitIndex x,orbit_index_bound x⟩
    have h0 : F 0 = 15552 := by
      norm_num [F,maskCertificate,walshCertWeight,show orbitIndex (0:Mask16)=0 by decide]
    have hhat : realMaskWalsh F 0 = 1990656 := by
      rw [show realMaskWalsh F 0 = _ from real_mask_walsh_int_cast 0 0]
      norm_num [walshCertExpected,show orbitIndex (0:Mask16)=0 by decide]
    have hs (s : Mask16) (hn : s ∉ bvRankBall pureBV 3) : realMaskWalsh F s ≤ 0 := by
      rw [show realMaskWalsh F s = _ from real_mask_walsh_int_cast 0 s]
      rw [order_four_rank_realization 3 s] at hn
      have hr : 3 < orbitRank (orbitIndex s) := lt_of_not_ge hn
      change (walshCertExpected 0 (orbitIndex s) : ℝ) ≤ 0
      exact_mod_cast primal3_sign_checked ⟨orbitIndex s,orbit_index_bound s⟩ hr
    exact ⟨F, hF, by rw [h0]; norm_num, hs, by rw [h0,hhat]; norm_num⟩
  · intro r hr
    change ∃ F : Mask16 → ℝ, (∀ x, 0 ≤ F x) ∧ 0 < F 0 ∧
      (∀ s, s ∉ bvRankBall pureBV 3 → realMaskWalsh F s ≤ 0) ∧
      realMaskWalsh F 0 / (65536 * F 0) = r at hr
    obtain ⟨F, hF, h0, hs, rfl⟩ := hr
    exact manuscript_collision3_certificate_optimal F hF h0 hs

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 10000 in
theorem manuscript_collision4_certificate_minimum :
    IsLeast (collisionCertificateValues 4) (5/41984 : ℝ) := by
  constructor
  · let F : Mask16 → ℝ := fun x => (maskCertificate 1 x : ℝ)
    have hF (x : Mask16) : 0 ≤ F x := by
      change (0 : ℝ) ≤ (walshCertWeight 1 (orbitIndex x) : ℝ)
      exact_mod_cast primal4_weight_nonnegative ⟨orbitIndex x,orbit_index_bound x⟩
    have h0 : F 0 = 53136 := by
      norm_num [F,maskCertificate,walshCertWeight,show orbitIndex (0:Mask16)=0 by decide]
    have hhat : realMaskWalsh F 0 = 414720 := by
      rw [show realMaskWalsh F 0 = _ from real_mask_walsh_int_cast 1 0]
      norm_num [walshCertExpected,show orbitIndex (0:Mask16)=0 by decide]
    have hs (s : Mask16) (hn : s ∉ bvRankBall pureBV 4) : realMaskWalsh F s ≤ 0 := by
      rw [show realMaskWalsh F s = _ from real_mask_walsh_int_cast 1 s]
      rw [order_four_rank_realization 4 s] at hn
      have hr : 4 < orbitRank (orbitIndex s) := lt_of_not_ge hn
      change (walshCertExpected 1 (orbitIndex s) : ℝ) ≤ 0
      exact_mod_cast primal4_sign_checked ⟨orbitIndex s,orbit_index_bound s⟩ hr
    exact ⟨F, hF, by rw [h0]; norm_num, hs, by rw [h0,hhat]; norm_num⟩
  · intro r hr
    change ∃ F : Mask16 → ℝ, (∀ x, 0 ≤ F x) ∧ 0 < F 0 ∧
      (∀ s, s ∉ bvRankBall pureBV 4 → realMaskWalsh F s ≤ 0) ∧
      realMaskWalsh F 0 / (65536 * F 0) = r at hr
    obtain ⟨F, hF, h0, hs, rfl⟩ := hr
    exact manuscript_collision4_certificate_optimal F hF h0 hs

end Nightfall.GEv6
