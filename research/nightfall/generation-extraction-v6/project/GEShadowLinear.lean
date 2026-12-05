import GEAnnihilatorWitnesses
import GETightExclusion
import GEOrderFourNineBitSupport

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
  exact mask_collision_frequency_slackness p F hp hp1 hF hF0 k hv hcert heq

/-- The star certificate forces every nonzero frequency of a saturating
law into exactly the six tight orbit classes. -/
theorem shadow3_saturation_tight (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hv : shadowVanish 3 p) (he : (∑ x, (p x)^2) = 1/512) :
    ∀ s, s ≠ 0 → realMaskWalsh p s ≠ 0 → isTightMask s := by
  exact shadow3_saturation_on_six_orbits p hp hp1 hv he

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
