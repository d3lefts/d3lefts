import VolumeII.Base
import Mathlib.Data.Fintype.Pi
namespace VolumeII.Parity
open Finset
abbrev Label := Fin 8
abbrev Mask := Finset Label
abbrev Eqns := Fin 4 → ZMod 2

theorem twice (a : Eqns) : a+a = 0 := by
  funext i
  exact (show ∀ x : ZMod 2, x+x = 0 by decide) (a i)

/-- A maximal zero-sum subfamily leaves at most four unused columns.
This argument needs neither row reduction nor a restriction to exactly four survivors. -/
theorem survive (f : Label → Eqns) : ∃ s : Mask, 4 ≤ s.card ∧ ∑ i ∈ s, f i = 0 := by
  let fs := (univ : Finset Mask).filter fun s => ∑ i ∈ s, f i = 0
  obtain ⟨s,hs,maximal⟩ := exists_max_image fs card ⟨∅,by simp [fs]⟩
  have zero := (mem_filter.mp hs).2
  refine ⟨s,?_,zero⟩
  by_contra! small
  have size : (univ : Finset Eqns).card < sᶜ.powerset.card := by
    rw [card_powerset,card_compl,card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) (by simp [Label];omega)
  obtain ⟨a,ha,b,hb,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to size
    (f:=fun t : Mask => ∑ i ∈ t, f i) (by intro i hi; exact mem_univ _)
  let u := a \ (a ∩ b)
  let v := b \ (a ∩ b)
  have val : ∑ i ∈ u, f i = ∑ i ∈ v, f i := by
    unfold u v
    rw [sum_sdiff_eq_sub inter_subset_left,sum_sdiff_eq_sub inter_subset_right,eq]
  have separate : Disjoint u v := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨(mem_sdiff.mp hi).1,(mem_sdiff.mp hj).1⟩)
  have sub : u ∪ v ⊆ sᶜ :=
    union_subset (sdiff_subset.trans (mem_powerset.mp ha)) (sdiff_subset.trans (mem_powerset.mp hb))
  have dis : Disjoint s (u ∪ v) := disjoint_left.mpr fun i h t => mem_compl.mp (sub t) h
  have extra : (u ∪ v).Nonempty := by
    by_contra n
    apply ne
    apply Subset.antisymm
    · intro i m
      by_contra out
      exact n ⟨i,mem_union_left _ (mem_sdiff.mpr ⟨m,fun k => out (mem_inter.mp k).2⟩)⟩
    · intro i m
      by_contra out
      exact n ⟨i,mem_union_right _ (mem_sdiff.mpr ⟨m,fun k => out (mem_inter.mp k).1⟩)⟩
  have bigger := maximal (s ∪ (u ∪ v)) (mem_filter.mpr ⟨mem_univ _,by
    rw [sum_union dis,sum_union separate,zero,val,twice,zero_add]⟩)
  rw [card_union_of_disjoint dis] at bigger
  have := card_pos.mpr extra
  omega

theorem eval (s : Mask) (f : Label → Eqns) (j : Fin 4) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => simp [sum_insert h,ih]

/-- Four masked binary parity constraints, in manuscript order. -/
theorem early (a b c d : Label → ZMod 2) :
    ∃ s : Mask, 4 ≤ s.card ∧ (∑ i ∈ s, a i) = 0 ∧ (∑ i ∈ s, b i) = 0 ∧
      (∑ i ∈ s, c i) = 0 ∧ (∑ i ∈ s, d i) = 0 := by
  let f : Label → Eqns := fun i j => if j = 0 then a i else
    if j = 1 then b i else if j = 2 then c i else d i
  obtain ⟨s,k,h⟩ := survive f
  have e (j : Fin 4) : ∑ i ∈ s, f i j = 0 := by rw [←eval,h];rfl
  refine ⟨s,k,?_,?_,?_,?_⟩
  · exact e 0
  · exact e 1
  · exact e 2
  · exact e 3

theorem early_disabled (a b : Label → ZMod 2) (x : Label) :
    ∃ s : Mask, 4 ≤ s.card ∧ x ∉ s ∧ (∑ i ∈ s, a i) = 0 ∧ (∑ i ∈ s, b i) = 0 := by
  obtain ⟨s,k,h,g,q,_⟩ := early a b (fun i => if i = x then 1 else 0) (fun _ => 0)
  refine ⟨s,k,?_,h,g⟩
  intro e
  simp [e] at q

end VolumeII.Parity
