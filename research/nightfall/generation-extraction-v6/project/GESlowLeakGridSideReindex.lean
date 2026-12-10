import Mathlib

namespace Nightfall.GEv6.InjectionLaw
open Finset

def gridLeft (i : ℕ) : Finset ℕ :=
  (range (i-1)).image (fun k => i-(k+1))

def gridRight (d i : ℕ) : Finset ℕ :=
  (range (d-i)).image (fun k => i+(k+1))

theorem grid_left_mem (i j : ℕ) : j ∈ gridLeft i ↔ 1≤j ∧ j < i := by
  simp only [gridLeft,mem_image,mem_range]
  constructor
  · rintro ⟨k,hk,h⟩
    omega
  · rintro ⟨h1,h2⟩
    exact ⟨i-j-1,by omega,by omega⟩

theorem grid_right_mem (d i j : ℕ) : j ∈ gridRight d i ↔ i < j ∧ j≤d := by
  simp only [gridRight,mem_image,mem_range]
  constructor
  · rintro ⟨k,hk,h⟩
    omega
  · rintro ⟨h1,h2⟩
    exact ⟨j-i-1,by omega,by omega⟩

theorem grid_sides_disjoint (d i : ℕ) : Disjoint (gridLeft i) (gridRight d i) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  have ha := (grid_left_mem i j).mp h1
  have hb := (grid_right_mem d i j).mp h2
  omega

theorem grid_sides_union (d i : ℕ) (hi : 1 ≤ i) (hid : i ≤ d) :
    gridLeft i ∪ gridRight d i = (Icc 1 d).erase i := by
  ext j
  simp only [mem_union,grid_left_mem,grid_right_mem,mem_erase,mem_Icc]
  omega

theorem grid_left_inj (i : ℕ) :
    Set.InjOn (fun k : ℕ => i-(k+1)) (range (i-1) : Set ℕ) := by
  intro a ha b hb e
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  change i-(a+1)=i-(b+1) at e
  omega

theorem grid_product_sides {M : Type} [CommMonoid M] (d i : ℕ) (hi : 1 ≤ i) (hid : i ≤ d)
    (f : ℕ → M) :
    (∏ j ∈ (Icc 1 d).erase i, f j) =
      (∏ k ∈ range (i-1), f (i-(k+1))) * (∏ k ∈ range (d-i), f (i+(k+1))) := by
  rw [← grid_sides_union d i hi hid,Finset.prod_union (grid_sides_disjoint d i), gridLeft, gridRight]
  rw [Finset.prod_image (grid_left_inj i)]
  rw [Finset.prod_image (show Set.InjOn (fun k : ℕ => i+(k+1)) (range (d-i) : Set ℕ) by
    intro a _ b _ e
    change i+(a+1)=i+(b+1) at e
    omega)]

theorem grid_sum_sides {M : Type} [AddCommMonoid M] (d i : ℕ) (hi : 1 ≤ i) (hid : i ≤ d)
    (f : ℕ → M) :
    (∑ j ∈ (Icc 1 d).erase i, f j) =
      (∑ k ∈ range (i-1), f (i-(k+1))) + (∑ k ∈ range (d-i), f (i+(k+1))) := by
  rw [← grid_sides_union d i hi hid,Finset.sum_union (grid_sides_disjoint d i), gridLeft, gridRight]
  rw [Finset.sum_image (grid_left_inj i)]
  rw [Finset.sum_image (show Set.InjOn (fun k : ℕ => i+(k+1)) (range (d-i) : Set ℕ) by
    intro a _ b _ e
    change i+(a+1)=i+(b+1) at e
    omega)]

end Nightfall.GEv6.InjectionLaw
