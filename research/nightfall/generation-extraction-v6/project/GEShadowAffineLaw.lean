import GEAnnihilatorWitnesses

/-! Exact affine-law transport for the linear obstruction in §11.7. -/
namespace Nightfall.GEv6
open Finset

noncomputable def maskAnnihilator (H : Finset Mask16) : Finset Mask16 := by
  classical
  exact univ.filter fun x => ∀ v ∈ H, maskWalshSign v x = 1

theorem mask_mem_annihilator (H : Finset Mask16) (x : Mask16) :
    x ∈ maskAnnihilator H ↔ ∀ v ∈ H, maskWalshSign v x = 1 := by
  classical
  simp [maskAnnihilator]

theorem mask_annihilator_space (H : Finset Mask16) : XorSpace (maskAnnihilator H) := by
  refine ⟨(mask_mem_annihilator H 0).mpr (fun v _ =>
    (maskSign_symm v 0).trans (maskSign_zero v)),?_⟩
  intro x hx y hy
  apply (mask_mem_annihilator H _).mpr
  intro v hv
  have h1 := (mask_mem_annihilator H x).mp hx v hv
  have h2 := (mask_mem_annihilator H y).mp hy v hv
  rw [maskSign_symm v (x ^^^ y),maskWalshSign_xor,maskSign_symm x v,maskSign_symm y v,h1,h2]
  norm_num

theorem mask_annihilator_law_formula (H : Finset Mask16) (hH : XorSpace H)
    (x : Mask16) :
    annihilatorLaw H x = if x ∈ maskAnnihilator H then (H.card : ℝ)/65536 else 0 := by
  classical
  by_cases hx : x ∈ maskAnnihilator H
  · rw [if_pos hx,annihilatorLaw,freq_walsh_card_of_no_flip H x ((mask_mem_annihilator H x).mp hx)]
  · rw [if_neg hx]
    obtain ⟨v,hv,hf⟩ : ∃ v ∈ H, maskWalshSign v x = -1 := by
      by_contra! hn
      apply hx
      apply (mask_mem_annihilator H x).mpr
      intro v hv
      have hh := hn v hv
      unfold maskWalshSign at hh ⊢
      by_cases hb : maskParity v x <;> simp_all
    simp [annihilatorLaw,freq_walsh_zero_of_flip H hH x v hv hf]

theorem mask_annihilator_card (H : Finset Mask16) (hH : XorSpace H) :
    ((maskAnnihilator H).card : ℝ) * (H.card : ℝ) = 65536 := by
  classical
  have h := annihilator_law_total H hH
  simp_rw [mask_annihilator_law_formula H hH] at h
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h
  have hf : (univ : Finset Mask16).filter (fun x => x ∈ maskAnnihilator H) =
      maskAnnihilator H := by ext; simp
  rw [hf] at h
  nlinarith

theorem mask_annihilator_involution (H : Finset Mask16) (hH : XorSpace H) :
    maskAnnihilator (maskAnnihilator H) = H := by
  have hsub : H ⊆ maskAnnihilator (maskAnnihilator H) := by
    intro v hv
    apply (mask_mem_annihilator _ _).mpr
    intro x hx
    exact (maskSign_symm x v).trans ((mask_mem_annihilator H x).mp hx v hv)
  have h1 := mask_annihilator_card H hH
  have h2 := mask_annihilator_card (maskAnnihilator H) (mask_annihilator_space H)
  have hp : (0 : ℝ) < (maskAnnihilator H).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0,(mask_annihilator_space H).1⟩
  have he : (((maskAnnihilator (maskAnnihilator H)).card : ℝ) - (H.card : ℝ)) *
      ((maskAnnihilator H).card : ℝ) = 0 := by nlinarith
  have hc : (maskAnnihilator (maskAnnihilator H)).card = H.card := by
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp.ne')
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

def xorTranslateLaw (a : Mask16) (p : Mask16 → ℝ) (x : Mask16) : ℝ := p (a ^^^ x)

theorem xor_translate_entropy (a : Mask16) (p : Mask16 → ℝ) :
    entropy (xorTranslateLaw a p) = entropy p := by
  unfold entropy xorTranslateLaw
  exact Equiv.sum_comp (maskXorEquiv a) (fun x => Real.negMulLog (p x))

theorem xor_translate_walsh (a : Mask16) (p : Mask16 → ℝ) (s : Mask16) :
    realMaskWalsh (xorTranslateLaw a p) s =
      (maskWalshSign a s : ℝ) * realMaskWalsh p s := by
  unfold realMaskWalsh xorTranslateLaw
  have he := Equiv.sum_comp (maskXorEquiv a)
    (fun x => p (a ^^^ x) * (maskWalshSign x s : ℝ))
  rw [← he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change p (a ^^^ (a ^^^ x)) * (maskWalshSign (a ^^^ x) s : ℝ) =
    (maskWalshSign a s : ℝ) * (p x * (maskWalshSign x s : ℝ))
  rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor,maskWalshSign_xor,Int.cast_mul]
  ring

noncomputable def uniformMaskAffineLaw (S : Finset Mask16) (a x : Mask16) : ℝ :=
  if (a ^^^ x) ∈ S then 1/(S.card : ℝ) else 0

theorem uniform_affine_is_translated_annihilator (S : Finset Mask16) (hS : XorSpace S)
    (a : Mask16) :
    uniformMaskAffineLaw S a = xorTranslateLaw a (annihilatorLaw (maskAnnihilator S)) := by
  funext x
  unfold uniformMaskAffineLaw xorTranslateLaw
  rw [mask_annihilator_law_formula _ (mask_annihilator_space S),mask_annihilator_involution S hS]
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0,hS.1⟩
  have h := mask_annihilator_card S hS
  have he : 1/(S.card : ℝ) = ((maskAnnihilator S).card : ℝ)/65536 := by
    field_simp
    nlinarith
  rw [he]

theorem feasible_affine_implies_avoiding (S : Finset Mask16) (hS : XorSpace S)
    (a : Mask16) (k : ℕ) (hv : shadowVanish k (uniformMaskAffineLaw S a)) :
    avoidsRankBall k (maskAnnihilator S) := by
  intro s hs hn hb
  have hz := hv s hb hn
  rw [uniform_affine_is_translated_annihilator S hS a,xor_translate_walsh,annihilator_law_walsh] at hz
  simp [freqIndicator,hs] at hz
  have hsign : maskWalshSign a s ≠ 0 := by
    unfold maskWalshSign
    split <;> decide
  exact hsign hz

end Nightfall.GEv6
