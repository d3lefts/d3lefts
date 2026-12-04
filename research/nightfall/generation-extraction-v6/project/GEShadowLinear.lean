import GEAnnihilatorWitnesses
import GETightExclusion

/-! Tightness and exhaustive exclusion for locality three. -/
namespace Nightfall.GEv6
open Finset

theorem star_weight_nonnegative (i : Fin 30) :
    0 ≤ walshCertWeight 4 i.val := by
  fin_cases i <;> decide

theorem star_sign_checked (i : Fin 30) :
    3 < orbitRank i.val → walshCertExpected 4 i.val ≤ 0 := by
  fin_cases i <;> decide

theorem star_strict_checked (i : Fin 30) :
    3 < orbitRank i.val → i.val ∉ tightIndices →
      walshCertExpected 4 i.val < 0 := by
  fin_cases i <;> decide

/-- Complementary slackness on the actual bit-mask probability space.
Every nonzero frequency with strictly negative certificate transform
vanishes in a collision-saturating law. -/
theorem concrete_collision_tight (p F : Mask16 → ℝ)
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
      rw [if_pos rfl,realMaskWalsh_zero,hp1,one_pow,mul_one]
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

/-- The star certificate forces every nonzero frequency of a saturating
law into exactly the six tight orbit classes. -/
theorem shadow3_saturation_tight (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hv : shadowVanish 3 p) (he : (∑ x, (p x)^2) = 1/512) :
    ∀ s, s ≠ 0 → realMaskWalsh p s ≠ 0 → isTightMask s := by
  let F : Mask16 → ℝ := fun x => (maskCertificate 4 x : ℝ)
  have hF : ∀ x, 0 ≤ F x := by
    intro x
    exact_mod_cast star_weight_nonnegative ⟨orbitIndex x,orbit_index_bound x⟩
  have h0 : F 0 = 1881792 := by
    norm_num [F,maskCertificate,walshCertWeight,show orbitIndex (0:Mask16)=0 by decide]
  have hhat : realMaskWalsh F 0 = 240869376 := by
    rw [show realMaskWalsh F 0 = _ from real_mask_walsh_int_cast 4 0]
    norm_num [walshCertExpected,show orbitIndex (0:Mask16)=0 by decide]
  have hs (s : Mask16) (hn : s ∉ bvRankBall pureBV 3) : realMaskWalsh F s ≤ 0 := by
    rw [show realMaskWalsh F s = _ from real_mask_walsh_int_cast 4 s]
    have hr : 3 < maskRank s := by
      apply Nat.lt_of_not_ge
      exact fun h => hn ((order_four_rank_realization 3 s).mpr h)
    exact_mod_cast star_sign_checked ⟨orbitIndex s,orbit_index_bound s⟩ hr
  have heq : (∑ x, (p x)^2) = realMaskWalsh F 0/(65536*F 0) := by
    rw [he,h0,hhat]
    norm_num
  intro s hs0 hpz
  have hr : s ∉ bvRankBall pureBV 3 := fun h => hpz (hv s h hs0)
  by_contra ht
  have hr' : 3 < maskRank s := by
    apply Nat.lt_of_not_ge
    exact fun h => hr ((order_four_rank_realization 3 s).mpr h)
  have hn : realMaskWalsh F s < 0 := by
    rw [show realMaskWalsh F s = _ from real_mask_walsh_int_cast 4 s]
    exact_mod_cast star_strict_checked ⟨orbitIndex s,orbit_index_bound s⟩ hr' ht
  exact hpz (concrete_collision_tight p F hp hp1 hF (by rw [h0]; norm_num)
    3 hv hs heq s hr hn)

/-- Every actual XOR-space avoiding B3 has strictly fewer than 128
elements. This is the end-to-end exclusion, not just exclusion inside
an unconnected list of tight masks. -/
theorem shadow3_no_seven (H : Finset Mask16) (hH : XorSpace H)
    (havoid : avoidsRankBall 3 H) : H.card < 128 := by
  let p := annihilatorLaw H
  have hn := annihilator_law_nonnegative H hH
  have ht := annihilator_law_total H hH
  have hv := annihilator_law_shadow 3 H havoid
  have hc := order_four_shadow3_collision p hn ht hv
  rw [show (∑ x, (p x)^2) = (H.card:ℝ)/65536 from annihilator_law_collision H] at hc
  have hcard : H.card ≤ 128 := by exact_mod_cast (show (H.card:ℝ) ≤ 128 by linarith)
  by_contra! hbad
  have he : H.card = 128 := le_antisymm hcard hbad
  have hsat : (∑ x, (p x)^2) = 1/512 := by
    rw [show (∑ x, (p x)^2) = (H.card:ℝ)/65536 from annihilator_law_collision H,he]
    norm_num
  have hT (s : Mask16) (hs : s ∈ H) (hs0 : s ≠ 0) : isTightMask s := by
    apply shadow3_saturation_tight p hn ht hv hsat s hs0
    rw [show realMaskWalsh p s = freqIndicator H s from annihilator_law_walsh H s]
    simp [freqIndicator,hs]
  exact (not_lt_of_ge hbad) (tight_no_seven H hH hT)

end Nightfall.GEv6
