import Models

namespace Nightfall.TensorCharacterV12.Wave2
open Finset
set_option maxHeartbeats 5000000
theorem sum_powerset_insert_eq {I : Type*} [DecidableEq I]
    (f : Finset I → ℝ) (S : Finset I) (a : I) (ha : a ∉ S) :
    (∑ T ∈ (insert a S).powerset, f T) =
      (∑ T ∈ S.powerset, f T) + ∑ T ∈ S.powerset, f (insert a T) := by sorry

theorem mobius_insert {I : Type*} [DecidableEq I]
    (f : Finset I → ℝ) (S : Finset I) (a : I) (ha : a ∉ S) :
    mobius f (insert a S) =
      mobius (fun T => f (insert a T)) S - mobius f S := by sorry

theorem mobius_reconstruct {I : Type*} [DecidableEq I]
    (f : Finset I → ℝ) (S : Finset I) :
    (∑ T ∈ S.powerset, mobius f T) = f S := by sorry

theorem colorings_mem {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (S : Finset I) (c col : I → K) :
    col ∈ colorings S c ↔ ∀ i ∈ S, col i = c i := by sorry

theorem colorings_card {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (S : Finset I) (c : I → K) :
    (colorings S c).card = Fintype.card K ^ (Fintype.card I - S.card) := by sorry

theorem disjoint_prescription {I K : Type*} [DecidableEq I] [Nonempty K]
    (U : K → Finset I) (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) :
    ∃ c : I → K, ∀ i a, a ∈ U i → c a = i := by sorry

theorem signed_color_sum {I K T : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (A : Finset T)
    (S : T → Finset I) (c : T → I → K) (w : T → ℝ) (v : ℕ)
    (hv : ∀ t ∈ A, (S t).card = v) :
    (∑ col : I → K, ∑ t ∈ A, if col ∈ colorings (S t) (c t) then w t else 0) =
      ((Fintype.card K : ℝ)^(Fintype.card I-v)) * ∑ t ∈ A, w t := by sorry

theorem dual_probe {B P : Type*} [Fintype B] [DecidableEq B] [Fintype P]
    (p D : B → P → ZMod 2) (c : B → ZMod 2) (i : B)
    (hd : ∀ j, ∑ x, D i x*p j x = if i = j then 1 else 0) :
    (∑ x, D i x*(∑ j, c j*p j x)) = c i := by sorry

theorem prefix_factor_match {B P K : Type*}
    [Fintype B] [DecidableEq B] [Fintype P]
    (p D : B → P → ZMod 2) (b : B → K → ZMod 2)
    (u : P → ZMod 2) (a : K → ZMod 2) (c d : B → ZMod 2)
    (hd : ∀ i j, ∑ x, D i x*p j x = if i = j then 1 else 0)
    (hold : ∀ x, u x = ∑ j, c j*p j x)
    (hnew : ∀ x y, u x*a y = ∑ j, d j*p j x*b j y)
    (ha : a ≠ 0) (hb : ∀ j, b j ≠ 0) :
    ∀ i, c i = d i ∧ (c i ≠ 0 → a = b i) := by sorry

theorem prefix_group_projection {B P K : Type*} [Fintype B] [Fintype K] [DecidableEq K]
    (p : B → P → ZMod 2) (b : B → K → ZMod 2)
    (u : P → ZMod 2) (a v : K → ZMod 2) (c : B → ZMod 2)
    (hold : ∀ x, u x = ∑ j, c j*p j x)
    (hmatch : ∀ j, c j ≠ 0 → a = b j) :
    ∀ x, (∑ j, if b j = v then c j*p j x else 0) =
      if a = v then u x else 0 := by sorry

end Nightfall.TensorCharacterV12.Wave2
