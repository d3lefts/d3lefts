import Geometry
namespace Nightfall.TensorCharacterV12.RobustList
open Finset
open Nightfall.TensorCharacterV12.RobustGeometry
set_option maxHeartbeats 15000000
theorem list_mem {I K A : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    (C : Finset (I → Bool)) (E : (K → A) → (I → Bool)) (R : (I → Bool) → (K → A))
    (H : Finset K) (m : K → A) (t : ℕ) (x : I → Bool) :
    x ∈ codeList C E R H m t ↔ x ∈ C ∧ hd (E (R x)) x ≤ t ∧ ∀ j ∉ H, R x j = m j := by sorry

theorem list_projection_injective {I K A : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    (C : Finset (I → Bool)) (E : (K → A) → (I → Bool)) (R : (I → Bool) → (K → A))
    (H : Finset K) (m : K → A) (D t : ℕ) (ht : 2*t < D)
    (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hd x y)
    (x y : I → Bool) (hx : x ∈ codeList C E R H m t) (hy : y ∈ codeList C E R H m t)
    (he : ∀ j ∈ H, R x j = R y j) : x = y := by sorry

theorem list_card_product {I K A : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    [DecidableEq A] (C : Finset (I → Bool)) (E : (K → A) → (I → Bool))
    (R : (I → Bool) → (K → A)) (H : Finset K) (m : K → A) (D t : ℕ)
    (ht : 2*t < D) (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hd x y)
    (allowed : K → Finset A) (ha : ∀ x ∈ C, ∀ j, R x j ∈ allowed j) :
    (codeList C E R H m t).card ≤ ∏ j : H, (allowed j.val).card := by sorry

theorem list_card_binary_recovery {I K A : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    [DecidableEq A] (C : Finset (I → Bool)) (E : (K → A) → (I → Bool))
    (R : (I → Bool) → (K → A)) (H : Finset K) (m : K → A) (D t r : ℕ)
    (ht : 2*t < D) (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hd x y)
    (allowed : K → Finset A) (ha : ∀ x ∈ C, ∀ j, R x j ∈ allowed j)
    (hsize : ∀ j, (allowed j).card ≤ 2^r) :
    (codeList C E R H m t).card ≤ min C.card (2^(r*H.card)) := by sorry

theorem finite_list_component_count {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
    (C : Finset X) (hC : C.Nonempty) (L : W → Finset X) (j : W → X → ℝ)
    (hj : ∀ w x, 0 ≤ j w x) (hX : ∀ x ∈ C, ∑ w, j w x = 1/(C.card:ℝ))
    (hL : ∀ w, L w ⊆ C) (Λ : ℕ) (hcard : ∀ w, (L w).card ≤ Λ)
    (eta : ℝ) (hs : 1-2*eta ≤ ∑ w,∑ x ∈ L w,j w x) :
    (1-2*eta)*(C.card:ℝ) ≤ (Fintype.card W:ℝ)*Λ := by sorry
end Nightfall.TensorCharacterV12.RobustList
