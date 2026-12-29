import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Count
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-! Core decision semantics. All types denote the admissible inputs. -/
namespace VolumeII
variable {X Y Z : Type}

def Determines (o : X → Y) (t : X → Z) : Prop :=
  ∀ x y, o x = o y → t x = t y

theorem decoder_iff [Nonempty Z] (o : X → Y) (t : X → Z) :
    (∃ d : Y → Z, ∀ x, d (o x) = t x) ↔ Determines o t := by
  classical
  constructor
  · rintro ⟨d,h⟩ x y e
    rw [← h x, ← h y, e]
  · intro h
    refine ⟨fun y => if a : ∃ x, o x = y then t a.choose else Classical.arbitrary Z, ?_⟩
    intro x
    have a : ∃ z, o z = o x := ⟨x,rfl⟩
    simp only [dite_eq_left a]
    exact h _ x a.choose_spec

theorem blocking_pair (o : X → Y) (t : X → Z) (x y : X)
    (same : o x = o y) (conflict : t x ≠ t y) : ¬ Determines o t :=
  fun h => conflict (h x y same)

theorem minimum_symbols [Fintype Y] [Fintype Z]
    (o : X → Y) (t : X → Z) (onto : Function.Surjective t)
    (h : Determines o t) : Fintype.card Z ≤ Fintype.card Y := by
  choose f hf using onto
  apply Fintype.card_le_of_injective (o ∘ f)
  intro i j e
  rw [← hf i, ← hf j]
  exact h _ _ e
end VolumeII
