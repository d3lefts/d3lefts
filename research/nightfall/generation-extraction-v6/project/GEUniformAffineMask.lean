import GEAnnihilatorWitnesses

namespace Nightfall.GEv6
open Finset Real
noncomputable section

def maskOrthogonal (D : Finset Mask16) : Finset Mask16 :=
  univ.filter (fun s => ∀ d ∈ D, maskWalshSign d s = 1)

theorem maskOrthogonal_space (D : Finset Mask16) : XorSpace (maskOrthogonal D) := by
  constructor
  · apply mem_filter.mpr
    exact ⟨mem_univ _, fun d _ => (maskSign_symm d 0).trans (maskSign_zero d)⟩
  · intro x hx y hy
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro d hd
    rw [maskSign_symm,maskWalshSign_xor,maskSign_symm x d,maskSign_symm y d,
      (mem_filter.mp hx).2 d hd,(mem_filter.mp hy).2 d hd,one_mul]

def maskUniform (D : Finset Mask16) (x : Mask16) : ℝ := freqIndicator D x / D.card

theorem maskUniform_walsh (D : Finset Mask16) (hD : XorSpace D) :
    realMaskWalsh (maskUniform D) = freqIndicator (maskOrthogonal D) := by
  funext s
  have h : realMaskWalsh (maskUniform D) s = realMaskWalsh (freqIndicator D) s / D.card := by
    unfold realMaskWalsh maskUniform
    rw [Finset.sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [h]
  by_cases hs : s ∈ maskOrthogonal D
  · have hc : (D.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨0,hD.1⟩)
    rw [freq_walsh_card_of_no_flip D s (mem_filter.mp hs).2,div_self hc]
    simp [freqIndicator,hs]
  · have hn : ¬ ∀ d ∈ D, maskWalshSign d s = 1 :=
      fun he => hs (mem_filter.mpr ⟨mem_univ _,he⟩)
    push_neg at hn
    obtain ⟨d,hd,hne⟩ := hn
    have hm : maskWalshSign d s = -1 := by
      unfold maskWalshSign at hne ⊢
      cases he : maskParity d s <;> simp_all [he]
    rw [freq_walsh_zero_of_flip D hD s d hd hm]
    simp [freqIndicator,hs]

theorem maskUniform_eq_annihilator (D : Finset Mask16) (hD : XorSpace D) :
    maskUniform D = annihilatorLaw (maskOrthogonal D) := by
  funext x
  unfold annihilatorLaw
  rw [← maskUniform_walsh D hD, real_mask_walsh_involution]
  ring

def uniformAffineMask (D : Finset Mask16) (a x : Mask16) : ℝ := maskUniform D (a ^^^ x)

theorem affine_mask_entropy (D : Finset Mask16) (hD : XorSpace D) (a : Mask16) :
    entropy (uniformAffineMask D a) = entropy (annihilatorLaw (maskOrthogonal D)) := by
  rw [← maskUniform_eq_annihilator D hD]
  exact (maskXorEquiv a).sum_comp (fun x => negMulLog (maskUniform D x))

theorem affine_mask_walsh (D : Finset Mask16) (hD : XorSpace D) (a s : Mask16) :
    realMaskWalsh (uniformAffineMask D a) s =
      (maskWalshSign a s : ℝ) * freqIndicator (maskOrthogonal D) s := by
  rw [← maskUniform_walsh D hD]
  unfold realMaskWalsh
  rw [← (maskXorEquiv a).sum_comp (fun x => uniformAffineMask D a x * (maskWalshSign x s : ℝ))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change maskUniform D (a ^^^ (a ^^^ x)) * (maskWalshSign (a ^^^ x) s : ℝ) = _
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, maskWalshSign_xor, Int.cast_mul]
  ring

theorem affine_mask_feasible_iff (k : ℕ) (D : Finset Mask16) (hD : XorSpace D) (a : Mask16) :
    shadowVanish k (uniformAffineMask D a) ↔ avoidsRankBall k (maskOrthogonal D) := by
  constructor
  · intro h s hs hne hb
    have hz := h s hb hne
    rw [affine_mask_walsh D hD, freqIndicator, if_pos hs, mul_one] at hz
    unfold maskWalshSign at hz
    cases he : maskParity a s <;> norm_num [he] at hz
  · intro h s hb hne
    have hs : s ∉ maskOrthogonal D := fun hm => h s hm hne hb
    simp [affine_mask_walsh D hD, freqIndicator, hs]

end
end Nightfall.GEv6
