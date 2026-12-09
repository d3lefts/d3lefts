import GESlowLeakFiniteKeyPattern

namespace Nightfall.GEv6.InjectionLaw
open Finset
noncomputable section
variable {I A B : Type} [Fintype I] [DecidableEq I] [DecidableEq A]

abbrev Outside (S : Finset I) := {i : I // i ∉ S}

def compatibleRestrictedKeys (S : Finset I) (a : ↥S → A) (k : I → B) : Prop :=
  SameCollisionPattern a (fun i : ↥S => k i.val)

def restrictedKeyPatternEquiv (S : Finset I) (a : ↥S → A) :
    {k : I → B // compatibleRestrictedKeys S a k} ≃
      (PatternClass a ↪ B) × (Outside S → B) where
  toFun k :=
    (keyPatternEquiv a ⟨fun i => k.val i.val,k.property⟩,fun i => k.val i.val)
  invFun w :=
    let k := (keyPatternEquiv (B:=B) a).symm w.1
    ⟨fun i => if h : i ∈ S then k.val ⟨i,h⟩ else w.2 ⟨i,h⟩, by
      intro i j
      simpa only [dif_pos i.property,dif_pos j.property] using k.property i j⟩
  left_inv k := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · simp only [dif_pos hi,Equiv.symm_apply_apply]
    · simp only [dif_neg hi]
  right_inv w := by
    apply Prod.ext
    · apply (keyPatternEquiv (B:=B) a).symm.injective
      rw [Equiv.symm_apply_apply]
      apply Subtype.ext
      funext i
      exact dif_pos i.property
    · funext i
      exact dif_neg i.property

theorem compatible_restricted_key_count (S : Finset I) (a : ↥S → A) [Fintype B] [DecidableEq B]
    [Fintype {k : I → B // compatibleRestrictedKeys S a k}] :
    Fintype.card {k : I → B // compatibleRestrictedKeys S a k} =
      (Fintype.card B).descFactorial ((univ : Finset ↥S).image a).card *
        (Fintype.card B) ^ (Fintype.card I-S.card) := by
  classical
  have hOutside : Fintype.card (Outside S)=Fintype.card I-S.card := by
    let e : Outside S ≃ ↥(Sᶜ) := Equiv.subtypeEquivRight fun i => (Finset.mem_compl : i∈Sᶜ ↔ i∉S).symm
    rw [Fintype.card_congr e,Fintype.card_coe,Finset.card_compl]
  rw [Fintype.card_congr (restrictedKeyPatternEquiv (B:=B) S a),
    Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fun,hOutside]
  simp

end
end Nightfall.GEv6.InjectionLaw
