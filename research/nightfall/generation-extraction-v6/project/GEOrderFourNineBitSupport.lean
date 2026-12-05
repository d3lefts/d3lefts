import GEConcreteShadow
import GEWalshEntropyEquality

/-! The concrete spatial condition at the nine-bit endpoint of §11.7.
The large subspace exclusion is not a dependency of this endpoint. -/
namespace Nightfall.GEv6
open Finset

theorem mask_collision_spatial_slackness (p F : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hF : ∀ x, 0 ≤ F x) (hF0 : 0 < F 0)
    (k : ℕ) (hv : shadowVanish k p)
    (hcert : ∀ s, s ∉ bvRankBall pureBV k → realMaskWalsh F s ≤ 0)
    (heq : (∑ x, (p x)^2) = realMaskWalsh F 0/(65536*F 0)) :
    ∀ d, d ≠ 0 → F d * maskAutocorrelation p d = 0 := by
  classical
  have hq0 : realMaskWalsh (maskAutocorrelation p) 0 = 1 := by
    rw [mask_autocorr_walsh,realMaskWalsh_zero,hp1,one_pow]
  have hq (s : Mask16) : 0 ≤ realMaskWalsh (maskAutocorrelation p) s := by
    rw [mask_autocorr_walsh]; exact sq_nonneg _
  have hz (s : Mask16) (hs : s ∈ bvRankBall pureBV k) (hn : s ≠ 0) :
      realMaskWalsh (maskAutocorrelation p) s = 0 := by
    rw [mask_autocorr_walsh,hv s hs hn]; norm_num
  have hu := collision_pairing_bound _ _ _ 0 (mask_rank_zero_mem k) hq0 hz hcert hq
  rw [realMaskWalsh_pairing] at hu
  have hM : 0 < (65536 : ℝ) := by norm_num
  have hD : (65536 : ℝ) * F 0 ≠ 0 := mul_ne_zero hM.ne' hF0.ne'
  have he : (65536 : ℝ) * (F 0 * maskAutocorrelation p 0) = realMaskWalsh F 0 := by
    rw [mask_autocorr_zero,heq,← mul_assoc,mul_div_cancel₀ _ hD]
  rw [← he] at hu
  let f : Mask16 → ℝ := fun x => F x * maskAutocorrelation p x
  have hupper : ∑ x, f x ≤ f 0 := by
    by_contra! hh
    exact (not_lt_of_ge hu) (mul_lt_mul_of_pos_left hh hM)
  have hn (x : Mask16) : 0 ≤ f x :=
    mul_nonneg (hF x) (mask_autocorr_nonnegative p hp x)
  have hrest : (∑ x ∈ (univ : Finset Mask16).erase 0, f x) ≤ 0 := by
    have hh := Finset.sum_erase_add (s := (univ : Finset Mask16)) f (mem_univ (0 : Mask16))
    linarith
  intro d hd
  have hle := Finset.single_le_sum (fun x (_ : x ∈ (univ : Finset Mask16).erase 0) => hn x)
    (Finset.mem_erase.mpr ⟨hd,mem_univ d⟩)
  exact le_antisymm (hle.trans hrest) (hn d)

theorem mask_autocorrelation_positive_on_support_xor (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) {a b : Mask16} (ha : 0 < p a) (hb : 0 < p b) :
    0 < maskAutocorrelation p (a ^^^ b) := by
  unfold maskAutocorrelation
  have h := Finset.single_le_sum
    (fun x (_ : x ∈ (univ : Finset Mask16)) => mul_nonneg (hp x) (hp (x ^^^ (a ^^^ b))))
    (mem_univ a)
  rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor] at h
  exact (mul_pos ha hb).trans_le h

private theorem star_nonnegative_checked (i : Fin 30) : 0 ≤ walshCertWeight 4 i.val := by
  fin_cases i <;> decide
private theorem star_offball_checked (i : Fin 30) :
    3 < orbitRank i.val → walshCertExpected 4 i.val ≤ 0 := by
  fin_cases i <;> decide

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 10000 in
theorem manuscript_shadow3_nine_bit_support_difference (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hv : shadowVanish 3 p) (h : entropy p / Real.log 2 = 9) :
    ∃ S : Finset Mask16, S.card = 512 ∧
      (∀ x, p x = if x ∈ S then 1/512 else 0) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ^^^ b ≠ 0 → maskCertificate 4 (a ^^^ b) = 0) := by
  have hlog : -Real.log (1/512 : ℝ) = 9 * Real.log 2 := by
    rw [show (1/512 : ℝ) = 1 / (2:ℝ)^9 by norm_num,
      Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by positivity),
      Real.log_one, Real.log_pow]
    ring
  have he : entropy p = -Real.log (1/512) := by
    rw [hlog]
    exact (div_eq_iff (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').mp h
  obtain ⟨hc,S,hS,hpS⟩ := nine_bit_collision_uniform_support p hp hp1
    (order_four_shadow3_collision p hp hp1 hv) he
  let F : Mask16 → ℝ := fun x => (maskCertificate 4 x : ℝ)
  have hF (x : Mask16) : 0 ≤ F x := by
    change (0 : ℝ) ≤ (walshCertWeight 4 (orbitIndex x) : ℝ)
    exact_mod_cast star_nonnegative_checked ⟨orbitIndex x,orbit_index_bound x⟩
  have h0 : F 0 = 1881792 := by
    norm_num [F,maskCertificate,walshCertWeight,show orbitIndex (0:Mask16)=0 by decide]
  have hhat : realMaskWalsh F 0 = 240869376 := by
    rw [show realMaskWalsh F 0 = _ from real_mask_walsh_int_cast 4 0]
    norm_num [walshCertExpected,show orbitIndex (0:Mask16)=0 by decide]
  have hs (s : Mask16) (hn : s ∉ bvRankBall pureBV 3) : realMaskWalsh F s ≤ 0 := by
    rw [show realMaskWalsh F s = _ from real_mask_walsh_int_cast 4 s]
    rw [order_four_rank_realization 3 s] at hn
    have hr : 3 < orbitRank (orbitIndex s) := lt_of_not_ge hn
    change 3 < orbitRank (orbitIndex s) at hr
    exact_mod_cast star_offball_checked ⟨orbitIndex s,orbit_index_bound s⟩ hr
  have heq : (∑ x, (p x)^2) = realMaskWalsh F 0/(65536*F 0) := by
    rw [hc,h0,hhat]
    norm_num
  have slack := mask_collision_spatial_slackness p F hp hp1 hF (by rw [h0]; norm_num) 3 hv hs heq
  refine ⟨S,hS,hpS,?_⟩
  intro a ha b hb hd
  have ha' : 0 < p a := by rw [hpS a,if_pos ha]; norm_num
  have hb' : 0 < p b := by rw [hpS b,if_pos hb]; norm_num
  have hpos := mask_autocorrelation_positive_on_support_xor p hp ha' hb'
  have hzero : F (a ^^^ b) = 0 := (mul_eq_zero.mp (slack _ hd)).resolve_right hpos.ne'
  change (maskCertificate 4 (a ^^^ b) : ℝ) = 0 at hzero
  exact_mod_cast hzero

theorem nine_bit_star_strict_checked (i : Fin 30) :
    3 < orbitRank i.val → i.val ∉ ([6,9,15,19,21,29] : List ℕ) →
      walshCertExpected 4 i.val < 0 := by
  fin_cases i <;> decide

/-- Complementary slackness on the actual bit-mask probability space.
Every nonzero frequency with strictly negative certificate transform
vanishes in a collision-saturating law. -/
theorem mask_collision_frequency_slackness (p F : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hF : ∀ x, 0 ≤ F x) (hF0 : 0 < F 0)
    (k : ℕ) (hv : shadowVanish k p)
    (hcert : ∀ s, s ∉ bvRankBall pureBV k → realMaskWalsh F s ≤ 0)
    (heq : (∑ x, (p x)^2) = realMaskWalsh F 0/(65536*F 0)) :
    ∀ s, s ∉ bvRankBall pureBV k → realMaskWalsh F s < 0 →
      realMaskWalsh p s = 0 := by
  classical
  let a : Mask16 → ℝ := fun s => realMaskWalsh F s * (realMaskWalsh p s)^2
  let b : Mask16 → ℝ := fun s => if s = 0 then realMaskWalsh F 0 else 0
  have hab (s : Mask16) : a s ≤ b s := by
    unfold a b
    by_cases hs : s = 0
    · subst s
      have hzero : realMaskWalsh p (0 : Mask16) = 1 := (realMaskWalsh_zero p).trans hp1
      rw [if_pos rfl,hzero,one_pow,mul_one]
    · rw [if_neg hs]
      by_cases hr : s ∈ bvRankBall pureBV k
      · simp [hv s hr hs]
      · exact mul_nonpos_of_nonpos_of_nonneg (hcert s hr) (sq_nonneg _)
  have hb : (∑ s, b s) = realMaskWalsh F 0 := by simp [b]
  have hlo : realMaskWalsh F 0 ≤ ∑ s, a s := by
    have h : F 0 * maskAutocorrelation p 0 ≤
        ∑ x, F x * maskAutocorrelation p x :=
      Finset.single_le_sum (fun x _ => mul_nonneg (hF x)
        (mask_autocorr_nonnegative p hp x)) (mem_univ 0)
    have hm := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 65536 by norm_num)
    rw [← realMaskWalsh_pairing,mask_autocorr_zero,heq] at hm
    have hD : (65536:ℝ)*F 0 ≠ 0 := mul_ne_zero (by norm_num) hF0.ne'
    have hcancel : (65536:ℝ)*(F 0*(realMaskWalsh F 0/(65536*F 0))) =
        realMaskWalsh F 0 := by field_simp [hF0.ne']
    rw [hcancel] at hm
    simpa only [mask_autocorr_walsh,a] using hm
  have hs : (∑ s : Mask16, (b s - a s)) = 0 := by
    rw [Finset.sum_sub_distrib,hb]
    have hu := Finset.sum_le_sum (fun s (_ : s ∈ (univ : Finset Mask16)) => hab s)
    rw [hb] at hu
    linarith
  intro s hr hn
  have hz : b s-a s ≤ 0 := by
    have h := Finset.single_le_sum (fun x _ => sub_nonneg.mpr (hab x)) (mem_univ s)
    rwa [hs] at h
  have he := le_antisymm hz (sub_nonneg.mpr (hab s))
  have hs0 : s ≠ 0 := fun h => hr (h ▸ mask_rank_zero_mem k)
  change (if s=0 then realMaskWalsh F 0 else 0)-realMaskWalsh F s*(realMaskWalsh p s)^2 = 0 at he
  rw [if_neg hs0,zero_sub,neg_eq_zero] at he
  have hh := (mul_eq_zero.mp he).resolve_left hn.ne
  rw [pow_two] at hh
  rcases mul_eq_zero.mp hh with h | h <;> exact h

section NineBitFourier
attribute [local irreducible] bvRankBall

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 10000 in
/-- The star certificate forces every nonzero frequency of a saturating
law into exactly the six tight orbit classes. -/
theorem shadow3_saturation_on_six_orbits (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hv : shadowVanish 3 p) (he : (∑ x, (p x)^2) = 1/512) :
    ∀ s, s ≠ 0 → realMaskWalsh p s ≠ 0 → orbitIndex s ∈ ([6,9,15,19,21,29] : List ℕ) := by
  let F : Mask16 → ℝ := fun x => (maskCertificate 4 x : ℝ)
  have hF : ∀ x, 0 ≤ F x := by
    intro x
    change (0 : ℝ) ≤ (walshCertWeight 4 (orbitIndex x) : ℝ)
    exact_mod_cast star_nonnegative_checked ⟨orbitIndex x,orbit_index_bound x⟩
  have h0 : F 0 = 1881792 := by
    norm_num [F,maskCertificate,walshCertWeight,show orbitIndex (0:Mask16)=0 by decide]
  have hhat : realMaskWalsh F 0 = 240869376 := by
    rw [show realMaskWalsh F 0 = _ from real_mask_walsh_int_cast 4 0]
    norm_num [walshCertExpected,show orbitIndex (0:Mask16)=0 by decide]
  have hs (s : Mask16) (hn : s ∉ bvRankBall pureBV 3) : realMaskWalsh F s ≤ 0 := by
    rw [show realMaskWalsh F s = _ from real_mask_walsh_int_cast 4 s]
    rw [order_four_rank_realization 3 s] at hn
    have hr : 3 < maskRank s := Nat.lt_of_not_ge hn
    exact_mod_cast star_offball_checked ⟨orbitIndex s,orbit_index_bound s⟩ hr
  have heq : (∑ x, (p x)^2) = realMaskWalsh F 0/(65536*F 0) := by
    rw [he,h0,hhat]
    norm_num
  intro s hs0 hpz
  have hr : s ∉ bvRankBall pureBV 3 := by
    intro hm
    exact hpz (hv s hm hs0)
  by_contra ht
  have hr' : 3 < maskRank s := by
    rw [order_four_rank_realization 3 s] at hr
    exact Nat.lt_of_not_ge hr
  have hn : realMaskWalsh F s < 0 := by
    rw [show realMaskWalsh F s = _ from real_mask_walsh_int_cast 4 s]
    change 3 < orbitRank (orbitIndex s) at hr'
    exact_mod_cast nine_bit_star_strict_checked ⟨orbitIndex s,orbit_index_bound s⟩ hr' ht
  exact hpz (mask_collision_frequency_slackness p F hp hp1 hF (by rw [h0]; norm_num)
    3 hv hs heq s hr hn)

/-- At the nine-bit endpoint, the actual Walsh transform has no mass
outside zero and the six named tight orbits. -/
theorem manuscript_shadow3_nine_bit_fourier_support (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hv : shadowVanish 3 p) (h : entropy p / Real.log 2 = 9) :
    ∀ s, s ≠ 0 → realMaskWalsh p s ≠ 0 →
      orbitIndex s ∈ ([6,9,15,19,21,29] : List ℕ) := by
  have hlog : -Real.log (1/512 : ℝ) = 9 * Real.log 2 := by
    rw [show (1/512 : ℝ) = 1 / (2:ℝ)^9 by norm_num,
      Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by positivity),
      Real.log_one, Real.log_pow]
    ring
  have he : entropy p = -Real.log (1/512) := by
    rw [hlog]
    exact (div_eq_iff (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').mp h
  have hc := (nine_bit_collision_uniform_support p hp hp1
    (order_four_shadow3_collision p hp hp1 hv) he).1
  exact shadow3_saturation_on_six_orbits p hp hp1 hv hc

end NineBitFourier
end Nightfall.GEv6
