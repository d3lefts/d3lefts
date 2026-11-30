import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace Nightfall.TensorCharacterV21
open Finset
set_option maxHeartbeats 15000000
abbrev Binary := ZMod 2

def binaryChar (z : Binary) : ℝ := if z = 0 then 1 else -1

theorem binaryChar_zero : binaryChar 0 = 1 := by simp [binaryChar]
theorem binaryChar_one : binaryChar 1 = -1 := by simp [binaryChar]
theorem binary_cases (a : Binary) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem binary_neg (a : Binary) : -a = a := by
  rcases binary_cases a with h|h <;> rw [h] <;> decide

theorem binaryChar_add (a b : Binary) :
    binaryChar (a+b) = binaryChar a * binaryChar b := by
  rcases binary_cases a with ha | ha <;> rcases binary_cases b with hb | hb
  · rw [ha,hb,zero_add,binaryChar_zero,mul_one]
  · rw [ha,hb,zero_add,binaryChar_zero,one_mul]
  · rw [ha,hb,add_zero,binaryChar_zero,mul_one]
  · have h : (1 : Binary) + 1 = 0 := by decide
    rw [ha,hb,h,binaryChar_zero,binaryChar_one]
    norm_num

def pair {P : Type*} [Fintype P] (s a : P → Binary) : Binary :=
  ∑ j, s j * a j

theorem pair_add_left {P : Type*} [Fintype P] (s t a : P → Binary) :
    pair (s+t) a = pair s a + pair t a := by
  simp [pair,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem pair_add_right {P : Type*} [Fintype P] (s a b : P → Binary) :
    pair s (a+b) = pair s a + pair s b := by
  simp [pair,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem character_sum {P : Type*} [Fintype P] [DecidableEq P] (a : P → Binary) :
    (∑ s : P → Binary, binaryChar (pair s a)) =
      if a = 0 then (Fintype.card (P → Binary) : ℝ) else 0 := by
  classical
  by_cases ha : a = 0
  · subst a
    simp [pair,binaryChar]
  · rw [if_neg ha]
    have hne : ∃ j, a j ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    obtain ⟨j,hj⟩ := hne
    have hj1 : a j = 1 := (binary_cases (a j)).resolve_left hj
    let e : P → Binary := fun k => if k = j then 1 else 0
    have hpair : pair e a = 1 := by
      unfold pair e
      rw [Finset.sum_eq_single j]
      · simp [hj1]
      · intro k _ hkj
        simp [hkj]
      · simp
    let shift : (P → Binary) ≃ (P → Binary) :=
      { toFun := fun s => s+e
        invFun := fun s => s-e
        left_inv := fun s => add_sub_cancel_right s e
        right_inv := fun s => sub_add_cancel s e }
    have hsum : (∑ s : P → Binary, binaryChar (pair (s+e) a)) =
        ∑ s : P → Binary, binaryChar (pair s a) := by
      exact Fintype.sum_equiv shift _ _ (fun s => rfl)
    simp_rw [pair_add_left, hpair, binaryChar_add, binaryChar_one, mul_neg, mul_one] at hsum
    rw [Finset.sum_neg_distrib] at hsum
    linarith

theorem actual_uniform_character_orthogonality {P : Type*} [Fintype P] [DecidableEq P]
    (a b : P → Binary) :
    (∑ s : P → Binary, binaryChar (pair s a)*binaryChar (pair s b)) =
      if a = b then (Fintype.card (P → Binary) : ℝ) else 0 := by
  classical
  simp_rw [← binaryChar_add, ← pair_add_right, character_sum]
  have h : a+b=0 ↔ a=b := by
    constructor
    · intro he
      funext j
      have hj := congrFun he j
      change a j+b j=0 at hj
      exact (eq_neg_of_add_eq_zero_left hj).trans (binary_neg _)
    · intro he
      subst b
      funext j
      change a j+a j=0
      rcases binary_cases (a j) with hz|hz <;> rw [hz] <;> decide
  by_cases hab : a=b
  · rw [if_pos (h.mpr hab),if_pos hab]
  · rw [if_neg (fun h0 => hab (h.mp h0)),if_neg hab]

def cubeSign (b : Bool) : ℝ := if b then 1 else -1
def secretSigns {I P : Type*} [Fintype P] (g : I → P → Binary)
    (s : P → Binary) : I → Bool := fun i => decide (pair s (g i)=0)

theorem cubeSign_character {I P : Type*} [Fintype P] (g : I → P → Binary)
    (s : P → Binary) (i : I) :
    cubeSign (secretSigns g s i) = binaryChar (pair s (g i)) := by
  by_cases h : pair s (g i)=0 <;> simp [cubeSign,secretSigns,binaryChar,h]

theorem actual_walsh_model {I P : Type*} [DecidableEq I] [Fintype P]
    (g : I → P → Binary) (s : P → Binary) (S : Finset I) :
    (∏ i ∈ S, cubeSign (secretSigns g s i)) = binaryChar (pair s (∑ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pair,binaryChar]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,cubeSign_character,
      pair_add_right,binaryChar_add]

end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.actual_uniform_character_orthogonality
#print axioms Nightfall.TensorCharacterV21.actual_walsh_model
