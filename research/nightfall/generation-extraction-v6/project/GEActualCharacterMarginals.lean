import GECharacterClassCount

/-! §8.3 actual character classes. Use a linear retraction only to reuse
the existing ambient expectation proof; values on C and the resulting
marginal are independent of that extension. The local matrix entries
are the explicit finite partial trace in the coordinate basis. -/
namespace Nightfall.GEv6.CharacterClassCount
open Finset Nightfall.GEv6.LocalMove Nightfall.GEv6.CharacterMarginals
open Nightfall.GEv6.WeylRank
open Classical
noncomputable section
variable {n : ℕ} (C : Submodule (ZMod 2) (Word n))

theorem code_retraction_exists :
    ∃ f : Word n →ₗ[ZMod 2] C, f.comp C.subtype = LinearMap.id := by
  exact LinearMap.exists_leftInverse_of_injective C.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)

def codeRetract : Word n →ₗ[ZMod 2] C :=
  Classical.choose (code_retraction_exists C)

theorem codeRetract_apply (x : C) : codeRetract C x.val = x := by
  have h := LinearMap.congr_fun (Classical.choose_spec (code_retraction_exists C)) x
  exact h

def extendDual (l : Module.Dual (ZMod 2) C) : Word n →ₗ[ZMod 2] ZMod 2 :=
  l.comp (codeRetract C)

theorem extendDual_apply (l : Module.Dual (ZMod 2) C) (x : C) :
    extendDual C l x.val = l x := by
  change l (codeRetract C x.val) = l x
  rw [codeRetract_apply]

theorem restrictDual_eq_iff_ambient (k : ℕ) (l m : Module.Dual (ZMod 2) C) :
    restrictDual (lowInCode C k) l = restrictDual (lowInCode C k) m ↔
      ∀ g ∈ lowSpan C k, extendDual C l g = extendDual C m g := by
  constructor
  · intro h g hg
    let x : C := ⟨g,lowSpan_le C k hg⟩
    let y : lowInCode C k := ⟨x,hg⟩
    have he := LinearMap.congr_fun h y
    change l x = m x at he
    change extendDual C l x.val = extendDual C m x.val
    rw [extendDual_apply,extendDual_apply,he]
  · intro h
    apply LinearMap.ext
    intro y
    change l y.val = m y.val
    rw [← extendDual_apply C l y.val,← extendDual_apply C m y.val]
    exact h y.val.val y.property

def normalizedExpect (l : Module.Dual (ZMod 2) C) (M : Matrix (Word n) (Word n) ℂ) : ℂ :=
  expect C (extendDual C l) M / ((codeSet C).card : ℂ)

theorem codeSet_card_ne_zero : ((codeSet C).card : ℂ) ≠ 0 := by
  have h : 0 < (codeSet C).card :=
    Finset.card_pos.mpr ⟨0,mem_codeSet.mpr C.zero_mem⟩
  exact_mod_cast h.ne'

theorem normalized_local_expect_iff (k : ℕ) (l m : Module.Dual (ZMod 2) C) :
    (∀ S : Finset (Fin n), S.card ≤ k → ∀ L : Matrix (S → ZMod 2) (S → ZMod 2) ℂ,
      normalizedExpect C l (localOpW S L) = normalizedExpect C m (localOpW S L)) ↔
        restrictDual (lowInCode C k) l = restrictDual (lowInCode C k) m := by
  rw [restrictDual_eq_iff_ambient,
    ← expect_local_eq_iff (C := C) (k := k) (extendDual C l) (extendDual C m)]
  constructor
  · intro h S hS L
    have he := h S hS L
    unfold normalizedExpect at he
    have hm := congrArg (fun z : ℂ => z * ((codeSet C).card : ℂ)) he
    simpa only [div_mul_cancel₀ _ (codeSet_card_ne_zero C)] using hm
  · intro h S hS L
    unfold normalizedExpect
    rw [h S hS L]

/-- Actual reduced density entries: trace out precisely the complement.
The character amplitudes are real signs; the normalization is 1/|C|. -/
def reducedCharacter (l : Module.Dual (ZMod 2) C) (S : Finset (Fin n)) :
    Matrix (S → ZMod 2) (S → ZMod 2) ℂ :=
  fun a b => (∑ u ∈ codeSet C, ∑ v ∈ codeSet C,
    if (∀ i, i ∉ S → u i = v i) ∧ (fun i : S => u i) = a ∧ (fun i : S => v i) = b
    then sgn (extendDual C l u) * sgn (extendDual C l v) else 0) /
      ((codeSet C).card : ℂ)

def localUnit {S : Finset (Fin n)} (a b : S → ZMod 2) :
    Matrix (S → ZMod 2) (S → ZMod 2) ℂ :=
  fun u v => if u=a ∧ v=b then 1 else 0

theorem reduced_entry_eq_expect (l : Module.Dual (ZMod 2) C) (S : Finset (Fin n))
    (a b : S → ZMod 2) :
    reducedCharacter C l S a b = normalizedExpect C l (localOpW S (localUnit a b)) := by
  unfold reducedCharacter normalizedExpect CharacterMarginals.expect
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : ∀ i, i ∉ S → u i = v i
  · by_cases hu : (fun i : S => u i)=a
    · by_cases hv : (fun i : S => v i)=b
      · simp [localOpW,localUnit,h,hu,hv]
      · simp [localOpW,localUnit,h,hu,hv]
    · simp [localOpW,localUnit,h,hu]
  · simp [localOpW,h]

theorem local_expect_matrixUnits (l : Module.Dual (ZMod 2) C) (S : Finset (Fin n))
    (L : Matrix (S → ZMod 2) (S → ZMod 2) ℂ) :
    normalizedExpect C l (localOpW S L) =
      ∑ a, ∑ b, L a b * reducedCharacter C l S a b := by
  unfold normalizedExpect reducedCharacter CharacterMarginals.expect
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  congr 1
  have he (u v : Word n) :
      sgn (extendDual C l u) * sgn (extendDual C l v) * localOpW S L u v =
        ∑ a : S → ZMod 2, ∑ b : S → ZMod 2, L a b *
          (if (∀ i, i ∉ S → u i = v i) ∧ (fun i : S => u i) = a ∧
            (fun i : S => v i) = b
          then sgn (extendDual C l u) * sgn (extendDual C l v) else 0) := by
    by_cases hc : ∀ i, i ∉ S → u i = v i
    · rw [localOpW,if_pos hc]
      rw [Finset.sum_eq_single (fun i : S => u i)]
      · rw [Finset.sum_eq_single (fun i : S => v i)]
        · simp [hc]
          split_ifs <;> first | ring | contradiction
        · intro b _ hb
          simp [hc,Ne.symm hb]
        · simp
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro b _
        simp [hc,Ne.symm ha]
      · simp
    · simp [localOpW,hc]
  let F (u v : Word n) (a b : S → ZMod 2) : ℂ :=
    L a b * (if (∀ i, i ∉ S → u i = v i) ∧ (fun i : S => u i) = a ∧
      (fun i : S => v i) = b
      then sgn (extendDual C l u) * sgn (extendDual C l v) else 0)
  simp_rw [he]
  simp only [Finset.mul_sum]
  change (∑ u ∈ codeSet C, ∑ v ∈ codeSet C, ∑ a, ∑ b, F u v a b) =
    ∑ a, ∑ b, ∑ u ∈ codeSet C, ∑ v ∈ codeSet C, F u v a b
  calc
    _ = ∑ u ∈ codeSet C, ∑ a, ∑ v ∈ codeSet C, ∑ b, F u v a b := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ u ∈ codeSet C, ∑ v ∈ codeSet C, ∑ b, F u v a b := by
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ u ∈ codeSet C, ∑ b, ∑ v ∈ codeSet C, F u v a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]

/-- The actual coordinate-reduced states have precisely the certified
dual restriction fibers, not only an ambient-extension count. -/
theorem reduced_character_eq_iff (k : ℕ) (l m : Module.Dual (ZMod 2) C) :
    (∀ S : Finset (Fin n), S.card ≤ k →
      reducedCharacter C l S = reducedCharacter C m S) ↔
      restrictDual (lowInCode C k) l = restrictDual (lowInCode C k) m := by
  rw [← normalized_local_expect_iff C k l m]
  constructor
  · intro h S hS L
    rw [local_expect_matrixUnits,local_expect_matrixUnits,h S hS]
  · intro h S hS
    ext a b
    rw [reduced_entry_eq_expect,reduced_entry_eq_expect,h S hS]

theorem reduced_character_class_card (k : ℕ) (l : Module.Dual (ZMod 2) C) :
    Nat.card {m : Module.Dual (ZMod 2) C // ∀ S : Finset (Fin n), S.card ≤ k →
        reducedCharacter C m S = reducedCharacter C l S} =
      2 ^ (Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) (lowSpan C k)) := by
  let e : {m : Module.Dual (ZMod 2) C // ∀ S : Finset (Fin n), S.card ≤ k →
        reducedCharacter C m S = reducedCharacter C l S} ≃
      {m : Module.Dual (ZMod 2) C // restrictDual (lowInCode C k) m =
        restrictDual (lowInCode C k) l} :=
    { toFun := fun m => ⟨m.val,(reduced_character_eq_iff C k m.val l).mp m.property⟩
      invFun := fun m => ⟨m.val,(reduced_character_eq_iff C k m.val l).mpr m.property⟩
      left_inv := fun m => Subtype.ext rfl
      right_inv := fun m => Subtype.ext rfl }
  exact (Nat.card_congr e).trans (character_class_card C k l)

end
end Nightfall.GEv6.CharacterClassCount
