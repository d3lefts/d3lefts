import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace Nightfall.TensorCharacterV21
open Finset
set_option maxHeartbeats 10000000

noncomputable def outsideBlock {I J A : Type*} [Fintype I] [DecidableEq I]
    (f : I → J → A) (S : Finset J) (b : I) : Finset I := by
  classical
  exact univ.filter (fun i => ∀ j ∉ S, f i j = f b j)

theorem mem_outsideBlock {I J A : Type*} [Fintype I] [DecidableEq I]
    (f : I → J → A) (S : Finset J) (a b : I) :
    a ∈ outsideBlock f S b ↔ ∀ j ∉ S, f a j = f b j := by
  classical
  simp [outsideBlock]

theorem block_same {I J A : Type*} [Fintype I] [DecidableEq I]
    (f : I → J → A) (S : Finset J) (a b : I)
    (h : a ∈ outsideBlock f S b) :
    outsideBlock f S a = outsideBlock f S b := by
  ext i
  rw [mem_outsideBlock,mem_outsideBlock]
  have he := (mem_outsideBlock f S a b).mp h
  constructor
  · intro hi j hj
    exact (hi j hj).trans (he j hj)
  · intro hi j hj
    exact (hi j hj).trans (he j hj).symm

theorem block_eq_or_disjoint {I J A : Type*} [Fintype I] [DecidableEq I]
    (f : I → J → A) (S : Finset J) (a b : I) :
    outsideBlock f S a = outsideBlock f S b ∨
      Disjoint (outsideBlock f S a) (outsideBlock f S b) := by
  by_cases h : Disjoint (outsideBlock f S a) (outsideBlock f S b)
  · exact Or.inr h
  · left
    rw [Finset.disjoint_left] at h
    push_neg at h
    obtain ⟨i,hi,hj⟩ := h
    exact (block_same f S i a hi).symm.trans (block_same f S i b hj)

theorem outsideBlock_card {I J A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (f : I → J → A) (hf : Function.Injective f) (b : I) (S : Finset J) :
    (outsideBlock f S b).card ≤ (Fintype.card A)^S.card := by
  classical
  have h := Finset.card_le_card_of_injOn (s := outsideBlock f S b)
    (t := (univ : Finset (S → A))) (fun a j => f a j.val)
    (fun _ _ => Finset.mem_univ _) (by
      intro a ha a' ha' he
      apply hf
      funext j
      by_cases hj : j ∈ S
      · exact congrFun he ⟨j,hj⟩
      · exact ((mem_outsideBlock f S a b).mp ha j hj).trans
          (((mem_outsideBlock f S a' b).mp ha' j hj).symm))
  simpa [Fintype.card_fun] using h

theorem actual_localization_cover {I J A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] (f : I → J → A) (hf : Function.Injective f)
    (S : Finset J) (U : Finset I) (hU : U.Nonempty)
    (h : ∀ i ∈ U, ∀ k ∈ U, ∀ j ∉ S, f i j = f k j) :
    (∀ b, b ∈ outsideBlock f S b) ∧
    (∀ a b, outsideBlock f S a = outsideBlock f S b ∨
      Disjoint (outsideBlock f S a) (outsideBlock f S b)) ∧
    (∀ b, (outsideBlock f S b).card ≤ (Fintype.card A)^S.card) ∧
    ∃ b ∈ U, U ⊆ outsideBlock f S b := by
  refine ⟨?_,block_eq_or_disjoint f S,fun b => outsideBlock_card f hf b S,?_⟩
  · intro b
    exact (mem_outsideBlock f S b b).mpr (fun _ _ => rfl)
  · obtain ⟨b,hb⟩ := hU
    exact ⟨b,hb,fun a ha => (mem_outsideBlock f S a b).mpr (h a ha b hb)⟩

end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.actual_localization_cover
