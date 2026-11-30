import RobustGeometry
import RobustListModels
namespace Nightfall.TensorCharacterV12.RobustList
open Finset
open Nightfall.TensorCharacterV12.RobustGeometry
set_option maxHeartbeats 15000000
theorem list_mem {I K A : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    (C : Finset (I → Bool)) (E : (K → A) → (I → Bool)) (R : (I → Bool) → (K → A))
    (H : Finset K) (m : K → A) (t : ℕ) (x : I → Bool) :
    x ∈ codeList C E R H m t ↔ x ∈ C ∧ hd (E (R x)) x ≤ t ∧ ∀ j ∉ H, R x j = m j := by
  classical
  simp [codeList]

theorem list_projection_injective {I K A : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    (C : Finset (I → Bool)) (E : (K → A) → (I → Bool)) (R : (I → Bool) → (K → A))
    (H : Finset K) (m : K → A) (D t : ℕ) (ht : 2*t < D)
    (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hd x y)
    (x y : I → Bool) (hx : x ∈ codeList C E R H m t) (hy : y ∈ codeList C E R H m t)
    (he : ∀ j ∈ H, R x j = R y j) : x = y := by
  obtain ⟨hxC,hxE,hxL⟩ := (list_mem C E R H m t x).mp hx
  obtain ⟨hyC,hyE,hyL⟩ := (list_mem C E R H m t y).mp hy
  have hR : R x = R y := by
    funext j
    by_cases hj : j ∈ H
    · exact he j hj
    · exact (hxL j hj).trans (hyL j hj).symm
  have htri := hd_triangle x (E (R x)) y
  rw [hd_symm x (E (R x)),hR] at htri
  rw [hR] at hxE
  by_contra hne
  have hh := hD x hxC y hyC hne
  omega

theorem list_card_product {I K A : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    [DecidableEq A] (C : Finset (I → Bool)) (E : (K → A) → (I → Bool))
    (R : (I → Bool) → (K → A)) (H : Finset K) (m : K → A) (D t : ℕ)
    (ht : 2*t < D) (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hd x y)
    (allowed : K → Finset A) (ha : ∀ x ∈ C, ∀ j, R x j ∈ allowed j) :
    (codeList C E R H m t).card ≤ ∏ j : H, (allowed j.val).card := by
  classical
  let B := codeList C E R H m t
  let F : {x // x ∈ B} → (∀ j : H, {a // a ∈ allowed j.val}) :=
    fun x j => ⟨R x.val j.val,ha x.val ((list_mem C E R H m t x.val).mp x.property).1 j.val⟩
  have hF : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    apply list_projection_injective C E R H m D t ht hD x.val y.val x.property y.property
    intro j hj
    exact congrArg Subtype.val (congrFun he ⟨j,hj⟩)
  have hc := Fintype.card_le_of_injective F hF
  simpa only [Fintype.card_coe,Fintype.card_pi,B] using hc

theorem list_card_binary_recovery {I K A : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    [DecidableEq A] (C : Finset (I → Bool)) (E : (K → A) → (I → Bool))
    (R : (I → Bool) → (K → A)) (H : Finset K) (m : K → A) (D t r : ℕ)
    (ht : 2*t < D) (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hd x y)
    (allowed : K → Finset A) (ha : ∀ x ∈ C, ∀ j, R x j ∈ allowed j)
    (hsize : ∀ j, (allowed j).card ≤ 2^r) :
    (codeList C E R H m t).card ≤ min C.card (2^(r*H.card)) := by
  classical
  apply le_min
  · apply Finset.card_le_card
    intro x hx
    exact ((list_mem C E R H m t x).mp hx).1
  · calc
      _ ≤ ∏ j : H, (allowed j.val).card :=
        list_card_product C E R H m D t ht hD allowed ha
      _ ≤ ∏ _j : H, 2^r := Finset.prod_le_prod' fun j _ => hsize j.val
      _ = _ := by simp [pow_mul]

theorem finite_list_component_count {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
    (C : Finset X) (hC : C.Nonempty) (L : W → Finset X) (j : W → X → ℝ)
    (hj : ∀ w x, 0 ≤ j w x) (hX : ∀ x ∈ C, ∑ w, j w x = 1/(C.card:ℝ))
    (hL : ∀ w, L w ⊆ C) (Λ : ℕ) (hcard : ∀ w, (L w).card ≤ Λ)
    (eta : ℝ) (hs : 1-2*eta ≤ ∑ w,∑ x ∈ L w,j w x) :
    (1-2*eta)*(C.card:ℝ) ≤ (Fintype.card W:ℝ)*Λ := by
  classical
  let U : Finset X := univ.biUnion L
  have hsub : ∀ w, L w ⊆ U := by
    intro w x hx
    exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,hx⟩
  have hUC : U ⊆ C := by
    intro x hx
    obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp hx
    exact hL w hw
  have hU : U.card ≤ Fintype.card W*Λ := by
    calc
      _ ≤ ∑ w : W,(L w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w : W,Λ := Finset.sum_le_sum fun w _ => hcard w
      _ = _ := by simp [Nat.mul_comm]
  have hmass : 1-2*eta ≤ (U.card:ℝ)/(C.card:ℝ) := by
    calc
      _ ≤ ∑ w,∑ x ∈ L w,j w x := hs
      _ ≤ ∑ w,∑ x ∈ U,j w x := by
        apply Finset.sum_le_sum
        intro w _
        exact Finset.sum_le_sum_of_subset_of_nonneg (hsub w) (fun x _ _ => hj w x)
      _ = ∑ x ∈ U,∑ w,j w x := Finset.sum_comm
      _ = _ := by
        calc
          _ = ∑ _x ∈ U,1/(C.card:ℝ) := Finset.sum_congr rfl fun x hx => hX x (hUC hx)
          _ = _ := by simp [div_eq_mul_inv]
  have hCpos : (0:ℝ) < C.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hC)
  have h1 := (le_div_iff₀ hCpos).mp hmass
  have h2 : (U.card:ℝ) ≤ (Fintype.card W:ℝ)*Λ := by exact_mod_cast hU
  exact h1.trans h2
end Nightfall.TensorCharacterV12.RobustList
