import GETensorTwoBallPartition

namespace Nightfall.GEv6.TensorAxis
open Classical

section
variable {A : Type*} [Fintype A]

/-- Finite cardinal additivity for a disjoint, exhaustive typed partition. -/
theorem card_of_two_strata (p q : A → Prop)
    [Fintype {a : A // p a}] [Fintype {a : A // q a}]
    (hcover : ∀ a, p a ∨ q a) (hdis : ∀ a, p a → ¬q a) :
    Fintype.card A = Fintype.card {a : A // p a} + Fintype.card {a : A // q a} := by
  classical
  let e : A ≃ ({a : A // p a} ⊕ {a : A // q a}) :=
    { toFun := fun a => if h : p a then Sum.inl ⟨a,h⟩ else Sum.inr ⟨a,(hcover a).resolve_left h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := by
        intro a
        dsimp only
        split <;> rfl
      right_inv := by
        intro a
        cases a with
        | inl a =>
          dsimp only [Sum.elim]
          rw [dif_pos a.property] <;> rfl
        | inr a =>
          dsimp only [Sum.elim]
          rw [dif_neg (fun h => hdis a.val h a.property)] <;> rfl }
  exact (Fintype.card_congr e).trans Fintype.card_sum

end

/-- Exact cardinality of the disjoint union of a subtype and its complement
inside any decidable finite predicate, using the restricted carrier. -/
theorem card_of_refined_strata {A : Type*} [Fintype A]
    (r p q : A → Prop) [Fintype {a : A // r a}]
    [Fintype {a : A // p a}] [Fintype {a : A // q a}]
    (hp : ∀ a, p a → r a) (hq : ∀ a, q a → r a)
    (hcover : ∀ a, r a → p a ∨ q a) (hdis : ∀ a, p a → ¬q a) :
    Fintype.card {a : A // r a} = Fintype.card {a : A // p a} + Fintype.card {a : A // q a} := by
  classical
  letI : Fintype {a : {a : A // r a} // p a.val} := Fintype.ofFinite _
  letI : Fintype {a : {a : A // r a} // q a.val} := Fintype.ofFinite _
  let ep : {a : {a : A // r a} // p a.val} ≃ {a : A // p a} :=
    { toFun := fun a => ⟨a.val.val,a.property⟩
      invFun := fun a => ⟨⟨a.val,hp a.val a.property⟩,a.property⟩
      left_inv := by rintro ⟨⟨a,hr⟩,ha⟩; rfl
      right_inv := by rintro ⟨a,ha⟩; rfl }
  let eq' : {a : {a : A // r a} // q a.val} ≃ {a : A // q a} :=
    { toFun := fun a => ⟨a.val.val,a.property⟩
      invFun := fun a => ⟨⟨a.val,hq a.val a.property⟩,a.property⟩
      left_inv := by rintro ⟨⟨a,hr⟩,ha⟩; rfl
      right_inv := by rintro ⟨a,ha⟩; rfl }
  exact (card_of_two_strata (fun a : {a : A // r a} => p a.val) (fun a => q a.val)
    (fun a => hcover a.val a.property) (fun a => hdis a.val)).trans
      (congrArg₂ Nat.add (Fintype.card_congr ep) (Fintype.card_congr eq'))

end Nightfall.GEv6.TensorAxis
