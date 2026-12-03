import GEConcreteShadow
import GETightExclusion

/-! Order-four shadow: actual Shannon bounds and the collision equality
constraint for the F* certificate. The support exclusion uses the checked
XOR-space search, not an assumed optimal affine shadow. -/
namespace Nightfall.GEv6
open Finset

theorem shadow_entropy_of_collision_cap (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (b : ℝ) (hb : (∑ x, (p x)^2) ≤ b) :
    -Real.log b ≤ entropy p := by
  have hx : ∃ x, 0 < p x := by
    by_contra! h
    have hn := Finset.sum_nonpos (fun x (_ : x ∈ (univ : Finset Mask16)) => h x)
    rw [hp1] at hn
    norm_num at hn
  obtain ⟨x, hx⟩ := hx
  have hpos : 0 < ∑ y, (p y)^2 :=
    (sq_pos_of_pos hx).trans_le
      (Finset.single_le_sum (fun y (_ : y ∈ (univ : Finset Mask16)) =>
        sq_nonneg (p y)) (mem_univ x))
  exact (neg_le_neg (Real.log_le_log hpos hb)).trans (entropy_ge_collision p hp hp1)

theorem order_four_shadow3_entropy_bits (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hv : shadowVanish 3 p) :
    9 ≤ entropy p / Real.log 2 := by
  have h := shadow_entropy_of_collision_cap p hp hp1 _
    (order_four_shadow3_collision p hp hp1 hv)
  have hlog : -Real.log (1/512 : ℝ) = 9 * Real.log 2 := by
    rw [show (1/512 : ℝ) = 1 / (2:ℝ)^9 by norm_num,
      Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by positivity),
      Real.log_one, Real.log_pow]
    ring
  rw [hlog] at h
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2 h

theorem order_four_shadow4_entropy_bits (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hv : shadowVanish 4 p) :
    Real.log (41984/5 : ℝ) / Real.log 2 ≤ entropy p / Real.log 2 := by
  have h := shadow_entropy_of_collision_cap p hp hp1 _
    (order_four_shadow4_collision p hp hp1 hv)
  have hlog : -Real.log (5/41984 : ℝ) = Real.log (41984/5 : ℝ) := by
    rw [Real.log_div (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (41984:ℝ) ≠ 0),
      Real.log_div (by norm_num : (41984:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0)]
    ring
  rw [hlog] at h
  exact div_le_div_of_nonneg_right h ((Real.log_pos (by norm_num : (1:ℝ) < 2)).le)

/-- Equality implies a zero at every strictly negative off-ball frequency. -/
theorem concrete_mask_collision_tight_support (p F : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hF : ∀ x, 0 ≤ F x) (hkF : 65536 * F 0 ≠ 0)
    (k : ℕ) (hv : shadowVanish k p)
    (hsign : ∀ s, s ∉ bvRankBall pureBV k → realMaskWalsh F s ≤ 0)
    (heq : (∑ x, (p x)^2) = realMaskWalsh F 0 / (65536 * F 0))
    (u : Mask16) (hu : u ∉ bvRankBall pureBV k)
    (huneg : realMaskWalsh F u < 0) : realMaskWalsh p u = 0 := by
  classical
  let a : Mask16 → ℝ := fun s => realMaskWalsh F s * (realMaskWalsh p s)^2
  let b : Mask16 → ℝ := fun s => if s = 0 then realMaskWalsh F 0 else 0
  have hab (s : Mask16) : a s ≤ b s := by
    unfold a b
    by_cases h : s = 0
    · subst s
      rw [if_pos rfl, realMaskWalsh_zero p, hp1, one_pow, mul_one]
    · rw [if_neg h]
      by_cases hs : s ∈ bvRankBall pureBV k
      · simp [hv s hs h]
      · exact mul_nonpos_of_nonpos_of_nonneg (hsign s hs) (sq_nonneg _)
  have hlo : realMaskWalsh F 0 ≤ ∑ s, a s := by
    have h := Finset.single_le_sum (fun s (_ : s ∈ (univ : Finset Mask16)) =>
      mul_nonneg (hF s) (mask_autocorr_nonnegative p hp s)) (mem_univ 0)
    have hc := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 65536)
    rw [← realMaskWalsh_pairing, mask_autocorr_zero, ← mul_assoc, heq,
      mul_div_cancel₀ _ hkF] at hc
    simpa only [a, mask_autocorr_walsh] using hc
  have hb : (∑ s, b s) = realMaskWalsh F 0 := by simp [b]
  have hsum : (∑ s, b s - a s) = 0 := by
    rw [Finset.sum_sub_distrib, hb]
    have hupper := Finset.sum_le_sum (fun s (_ : s ∈ (univ : Finset Mask16)) => hab s)
    rw [hb] at hupper
    linarith
  have hterm : b u - a u ≤ 0 := by
    have h := Finset.single_le_sum (fun s (_ : s ∈ (univ : Finset Mask16)) =>
      sub_nonneg.mpr (hab s)) (mem_univ u)
    simpa only [hsum] using h
  have hzero : b u - a u = 0 := le_antisymm hterm (sub_nonneg.mpr (hab u))
  have hne : u ≠ 0 := fun h => hu (by simpa [h] using mask_rank_zero_mem k)
  change (if u = 0 then realMaskWalsh F 0 else 0) -
    realMaskWalsh F u * (realMaskWalsh p u)^2 = 0 at hzero
  rw [if_neg hne, zero_sub, neg_eq_zero] at hzero
  exact pow_eq_zero ((mul_eq_zero.mp hzero).resolve_left huneg.ne)

theorem star_weight_nonnegative (i : Fin 30) : 0 ≤ walshCertWeight 4 i.val := by
  fin_cases i <;> decide

theorem star_offball_nonpositive (i : Fin 30) :
    3 < orbitRank i.val → walshCertExpected 4 i.val ≤ 0 := by
  fin_cases i <;> decide

theorem star_offball_strict (i : Fin 30) :
    3 < orbitRank i.val → i.val ∉ tightIndices → walshCertExpected 4 i.val < 0 := by
  fin_cases i <;> decide

theorem order_four_shadow3_equality_tight (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hv : shadowVanish 3 p)
    (heq : (∑ x, (p x)^2) = 1/512)
    (u : Mask16) (hu : u ≠ 0) (hwalsh : realMaskWalsh p u ≠ 0) :
    isTightMask u := by
  let F : Mask16 → ℝ := fun x => (maskCertificate 4 x : ℝ)
  have hF (x : Mask16) : 0 ≤ F x := by
    exact_mod_cast star_weight_nonnegative ⟨orbitIndex x, orbit_index_bound x⟩
  have hz : orbitIndex (0:Mask16) = 0 := by decide
  have hF0 : F 0 = 1881792 := by norm_num [F, maskCertificate, walshCertWeight, hz]
  have hFhat (s : Mask16) : realMaskWalsh F s =
      (walshCertExpected 4 (orbitIndex s) : ℝ) := real_mask_walsh_int_cast 4 s
  have hcap : (∑ x, (p x)^2) = realMaskWalsh F 0 / (65536 * F 0) := by
    rw [heq, hF0, hFhat, hz]
    norm_num [walshCertExpected]
  have hnonmem (s : Mask16) (hs : s ∉ bvRankBall pureBV 3) :
      3 < orbitRank (orbitIndex s) :=
    lt_of_not_ge (fun h => hs ((order_four_rank_realization 3 s).mpr h))
  have hsign (s : Mask16) (hs : s ∉ bvRankBall pureBV 3) :
      realMaskWalsh F s ≤ 0 := by
    rw [hFhat]
    exact_mod_cast star_offball_nonpositive ⟨orbitIndex s, orbit_index_bound s⟩ (hnonmem s hs)
  have huoff : u ∉ bvRankBall pureBV 3 := fun h => hwalsh (hv u h hu)
  by_contra ht
  have hlt : realMaskWalsh F u < 0 := by
    rw [hFhat]
    exact_mod_cast star_offball_strict ⟨orbitIndex u, orbit_index_bound u⟩
      (hnonmem u huoff) ht
  exact hwalsh (concrete_mask_collision_tight_support p F hp hp1 hF
    (by rw [hF0]; norm_num) 3 hv hsign hcap u huoff hlt)

/-- A collision-equality law cannot have a Fourier support containing a
128-element XOR subspace. The affine-annihilator identification is separate. -/
theorem order_four_shadow3_equality_excludes_large_fourier_space
    (p : Mask16 → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hv : shadowVanish 3 p) (heq : (∑ x, (p x)^2) = 1/512)
    (H : Finset Mask16) (hH : XorSpace H)
    (hfreq : ∀ u ∈ H, u ≠ 0 → realMaskWalsh p u ≠ 0) : H.card < 128 := by
  apply tight_no_seven H hH
  intro u hm hu
  exact order_four_shadow3_equality_tight p hp hp1 hv heq u hu (hfreq u hm hu)

end Nightfall.GEv6
