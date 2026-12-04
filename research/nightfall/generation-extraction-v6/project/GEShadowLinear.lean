import GEOrderFourFrequencySupport
import GEConcreteShadow
import GETightExclusion

/-! Close the logical bridge between the actual Walsh collision equality
and the exhaustive subspace exclusion. An XOR-space H in frequency space
has inverse transform equal to the uniform law on its annihilator.
This is proved by character cancellation, without assuming the
annihilator cardinality or the collision bound. -/
namespace Nightfall.GEv6
open Finset Real

def freqIndicator (H : Finset Mask16) (s : Mask16) : ℝ :=
  if s ∈ H then 1 else 0

noncomputable def annihilatorLaw (H : Finset Mask16) (x : Mask16) : ℝ :=
  realMaskWalsh (freqIndicator H) x / 65536

theorem freqIndicator_translate (H : Finset Mask16) (hH : XorSpace H)
    (v : Mask16) (hv : v ∈ H) (x : Mask16) :
    freqIndicator H (v ^^^ x) = freqIndicator H x := by
  have he : v ^^^ x ∈ H ↔ x ∈ H := by
    constructor
    · intro h
      have hh := hH.2 v hv (v ^^^ x) h
      rwa [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor] at hh
    · intro h
      exact hH.2 v hv x h
  simp [freqIndicator,he]

theorem freq_walsh_zero_of_flip (H : Finset Mask16) (hH : XorSpace H)
    (x v : Mask16) (hv : v ∈ H) (hf : maskWalshSign v x = -1) :
    realMaskWalsh (freqIndicator H) x = 0 := by
  unfold realMaskWalsh
  have he := Equiv.sum_comp (maskXorEquiv v)
    (fun s => freqIndicator H s * (maskWalshSign s x : ℝ))
  change (∑ s : Mask16, freqIndicator H (v ^^^ s) *
      (maskWalshSign (v ^^^ s) x : ℝ)) =
    ∑ s : Mask16, freqIndicator H s * (maskWalshSign s x : ℝ) at he
  simp only [freqIndicator_translate H hH v hv, maskWalshSign_xor,
    Int.cast_mul,hf,Int.cast_neg,Int.cast_one,neg_one_mul,mul_neg,
    Finset.sum_neg_distrib] at he
  linarith

theorem freq_walsh_card_of_no_flip (H : Finset Mask16) (x : Mask16)
    (h : ∀ v ∈ H, maskWalshSign v x = 1) :
    realMaskWalsh (freqIndicator H) x = H.card := by
  classical
  unfold realMaskWalsh
  calc
    _ = ∑ s ∈ H, freqIndicator H s * (maskWalshSign s x : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      simp [freqIndicator,hs]
    _ = ∑ s ∈ H, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro s hs
      simp [freqIndicator,hs,h s hs]
    _ = _ := by simp

theorem annihilator_law_nonnegative (H : Finset Mask16) (hH : XorSpace H)
    (x : Mask16) : 0 ≤ annihilatorLaw H x := by
  classical
  unfold annihilatorLaw
  by_cases h : ∃ v ∈ H, maskWalshSign v x = -1
  · obtain ⟨v,hv,hf⟩ := h
    rw [freq_walsh_zero_of_flip H hH x v hv hf,zero_div]
  · have he : ∀ v ∈ H, maskWalshSign v x = 1 := by
      intro v hv
      have hn : maskWalshSign v x ≠ -1 := fun he => h ⟨v,hv,he⟩
      unfold maskWalshSign at hn ⊢
      by_cases h : maskParity v x <;> simp_all
    rw [freq_walsh_card_of_no_flip H x he]
    positivity

/-- Actual Walsh inversion on the 16-bit binary coefficient space. -/
theorem real_mask_walsh_involution (f : Mask16 → ℝ) (s : Mask16) :
    realMaskWalsh (realMaskWalsh f) s = 65536 * f s := by
  classical
  unfold realMaskWalsh
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : Mask16, f x * (∑ y : Mask16,
        (maskWalshSign x y : ℝ)*(maskWalshSign y s : ℝ)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      have he (x : Mask16) : (∑ y : Mask16,
          (maskWalshSign x y : ℝ)*(maskWalshSign y s : ℝ)) =
          if x = s then 65536 else 0 := by
        calc
          _ = ∑ y : Mask16, (maskWalshSign x y : ℝ)*(maskWalshSign s y : ℝ) := by
            apply Finset.sum_congr rfl
            intro y _
            rw [maskSign_symm y s]
          _ = _ := maskSign_orthogonality x s
      simp_rw [he,mul_ite,mul_zero]
      rw [Finset.sum_eq_single s]
      · simp; ring
      · intro x _ hx
        simp [hx]
      · simp

theorem annihilator_law_walsh (H : Finset Mask16) (s : Mask16) :
    realMaskWalsh (annihilatorLaw H) s = freqIndicator H s := by
  unfold annihilatorLaw
  have he : realMaskWalsh (fun x => realMaskWalsh (freqIndicator H) x / 65536) s =
      realMaskWalsh (realMaskWalsh (freqIndicator H)) s / 65536 := by
    unfold realMaskWalsh
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he,real_mask_walsh_involution]
  ring

theorem annihilator_law_total (H : Finset Mask16) (hH : XorSpace H) :
    ∑ x, annihilatorLaw H x = 1 := by
  rw [← realMaskWalsh_zero, annihilator_law_walsh]
  simp [freqIndicator,hH.1]

theorem annihilator_law_collision (H : Finset Mask16) :
    ∑ x, (annihilatorLaw H x)^2 = (H.card : ℝ)/65536 := by
  have h := realMaskWalsh_pairing (annihilatorLaw H) (annihilatorLaw H)
  simp_rw [annihilator_law_walsh] at h
  have hi (s : Mask16) : freqIndicator H s * freqIndicator H s =
      if s ∈ H then (1:ℝ) else 0 := by
    by_cases hs : s ∈ H <;> simp [freqIndicator,hs]
  simp_rw [hi] at h
  rw [← Finset.sum_filter] at h
  simp at h
  simp_rw [← pow_two] at h
  linarith

def avoidsRankBall (k : ℕ) (H : Finset Mask16) : Prop :=
  ∀ s ∈ H, s ≠ 0 → s ∉ bvRankBall pureBV k

theorem annihilator_law_shadow (k : ℕ) (H : Finset Mask16)
    (hH : avoidsRankBall k H) : shadowVanish k (annihilatorLaw H) := by
  intro s hs hne
  rw [annihilator_law_walsh]
  have hn : s ∉ H := fun h => hH s h hne hs
  simp [freqIndicator,hn]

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
