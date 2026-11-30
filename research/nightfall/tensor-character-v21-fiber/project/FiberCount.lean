import FiberModels
import TensorZeroCircuitDecomposition
import TensorSymmetricDifferenceXor
import Mathlib.Data.Nat.Choose.Basic

namespace Nightfall.TensorCharacterV12.FiberCount
open Finset
open Nightfall.TensorCharacterV12.Wave6
open Nightfall.StructuralInformation.TensorMinimalZeroCircuit
open Nightfall.StructuralInformation.TensorZeroCircuitDecomposition
open Nightfall.StructuralInformation.TensorSymmetricDifferenceXor
set_option maxHeartbeats 15000000
noncomputable def varying {I J A : Type*} [Fintype J] [DecidableEq J]
    (f : I → J → A) (E : Finset I) : Finset J := by
  classical
  exact univ.filter (fun j => ∃ a ∈ E, ∃ b ∈ E, f a j ≠ f b j)

noncomputable def sites {I J A : Type*} [Fintype J] [DecidableEq J]
    (f : I → J → A) : List (Finset I) → Finset J
  | [] => ∅
  | E :: rest => varying f E ∪ sites f rest

noncomputable def matchRows {I J A : Type*} [Fintype I] [DecidableEq I]
    (f : I → J → A) (b : I) (S : Finset J) : Finset I := by
  classical
  exact univ.filter (fun a => ∀ j ∉ S, f a j = f b j)

noncomputable def eligible {I J A : Type*} [Fintype I] [DecidableEq I]
    (f : I → J → A) (B : Finset I) (S : Finset J) : Finset I :=
  B.biUnion (fun b => matchRows f b S)

noncomputable def shortSupports {I : Type*} [DecidableEq I]
    (R : Finset I) (d : ℕ) : Finset (Finset I) :=
  (Icc 1 d).biUnion (fun k => R.powersetCard k)

noncomputable def primitiveFiber {I G : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup G] (g : I → G) (d : ℕ) (z : G) : Finset (Finset I) := by
  classical
  exact univ.filter (fun U => Primitive g U ∧ U.card ≤ d ∧ (∑ i ∈ U, g i) = z)

def Kbound (L Q d : ℕ) : ℕ :=
  max 1 (∑ j ∈ range (min L (2*d-2)+1),
    L.choose j * ∑ u ∈ Icc 1 d, (d*Q^j).choose u)

theorem mem_blocksUnion_iff {I : Type*} [DecidableEq I]
    (parts : List (Finset I)) (a : I) :
    a ∈ blocksUnion parts ↔ ∃ E ∈ parts, a ∈ E := by
  induction parts with
  | nil => simp [blocksUnion]
  | cons E rest ih =>
    simp only [blocksUnion,Finset.mem_union,ih,List.mem_cons]
    constructor
    · rintro (h | ⟨F,hF,ha⟩)
      · exact ⟨E,Or.inl rfl,h⟩
      · exact ⟨F,Or.inr hF,ha⟩
    · rintro ⟨F,hF,ha⟩
      rcases hF with rfl | hF
      · exact Or.inl ha
      · exact Or.inr ⟨F,hF,ha⟩

theorem varying_subset_sites {I J A : Type*} [Fintype J] [DecidableEq J]
    (f : I → J → A) (parts : List (Finset I)) (E : Finset I) (hE : E ∈ parts) :
    varying f E ⊆ sites f parts := by
  induction parts with
  | nil => simp at hE
  | cons F rest ih =>
    simp only [List.mem_cons] at hE
    rcases hE with rfl | hE
    · exact Finset.subset_union_left
    · exact (ih hE).trans Finset.subset_union_right

theorem sites_budget {I J A : Type*} [Fintype J] [DecidableEq J]
    (f : I → J → A) (parts : List (Finset I))
    (h : ∀ E ∈ parts, (varying f E).card+2 ≤ E.card) :
    (sites f parts).card+2*parts.length ≤ (parts.map Finset.card).sum := by
  induction parts with
  | nil => simp [sites]
  | cons E rest ih =>
    have hE := h E (by simp)
    have hr := ih (fun F hF => h F (by simp [hF]))
    have hu := Finset.card_union_le (varying f E) (sites f rest)
    simp only [sites,List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem primitive_pair_cover {I J A G : Type*} [DecidableEq I]
    [Fintype J] [DecidableEq J] [AddCommGroup G]
    (f : I → J → A) (g : I → G) (h₂ : ∀ x : G,x+x=0)
    (hlocal : ∀ E : Finset I, IsMinimalZeroCircuit g E →
      (varying f E).card+2 ≤ E.card)
    (U B : Finset I) (d : ℕ) (hU : U.card ≤ d) (hB : B.card ≤ d)
    (hp : Primitive g U) (hq : Primitive g B)
    (heq : (∑ i ∈ U,g i) = ∑ i ∈ B,g i) :
    ∃ S : Finset J, S.card ≤ 2*d-2 ∧
      ∀ a ∈ U, ∃ b ∈ B, ∀ j ∉ S, f a j = f b j := by
  classical
  by_cases hsame : U = B
  · subst U
    exact ⟨∅,by simp,fun a ha => ⟨a,ha,fun _ _ => rfl⟩⟩
  let D := (U \ B) ∪ (B \ U)
  have hz : (∑ i ∈ D,g i) = 0 :=
    equal_sums_imply_zero_symmetric_difference h₂ U B g heq
  obtain ⟨parts,hcert,hcard,hunion⟩ := exists_disjoint_minimal_circuit_partition g D hz
  have hlen : 0 < parts.length := by
    cases parts with
    | nil =>
      simp only [blocksUnion] at hunion
      exfalso
      apply hsame
      ext i
      constructor
      · intro hi
        by_contra hn
        have hm : i ∈ D := Finset.mem_union.mpr
          (Or.inl (Finset.mem_sdiff.mpr ⟨hi,hn⟩))
        rw [← hunion] at hm
        simpa using hm
      · intro hi
        by_contra hn
        have hm : i ∈ D := Finset.mem_union.mpr
          (Or.inr (Finset.mem_sdiff.mpr ⟨hi,hn⟩))
        rw [← hunion] at hm
        simpa using hm
    | cons E rest => simp
  have hDcard : D.card ≤ U.card+B.card := by
    have hu := Finset.card_union_le (U \ B) (B \ U)
    have h₁ : (U \ B).card ≤ U.card := Finset.card_le_card Finset.sdiff_subset
    have h₂' : (B \ U).card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
    change D.card ≤ U.card+B.card
    dsimp [D]
    omega
  have hsites := sites_budget f parts (fun E hE => hlocal E (hcert E hE))
  rw [hcard] at hsites
  refine ⟨sites f parts,by omega,?_⟩
  intro a ha
  by_cases hab : a ∈ B
  · exact ⟨a,hab,fun _ _ => rfl⟩
  have haD : a ∈ D := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨ha,hab⟩))
  rw [← hunion] at haD
  obtain ⟨E,hE,haE⟩ := (mem_blocksUnion_iff parts a).mp haD
  have hsub : E ⊆ D := by
    intro i hi
    rw [← hunion]
    exact (mem_blocksUnion_iff parts i).mpr ⟨E,hE,hi⟩
  have hcross : ∃ b ∈ E, b ∈ B := by
    by_contra! hn
    have hEU : E ⊆ U := by
      intro i hi
      rcases Finset.mem_union.mp (hsub hi) with h | h
      · exact (Finset.mem_sdiff.mp h).1
      · exact False.elim (hn i hi (Finset.mem_sdiff.mp h).1)
    have hEcert := hcert E hE
    exact hp E hEU hEcert.1 hEcert.2.1
  obtain ⟨b,hbE,hbB⟩ := hcross
  refine ⟨b,hbB,fun j hj => ?_⟩
  by_contra hn
  apply hj
  apply varying_subset_sites f parts E hE
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,haE,b,hbE,hn⟩

theorem matchRows_card {I J A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] (f : I → J → A) (hf : Function.Injective f) (b : I)
    (S : Finset J) :
    (matchRows f b S).card ≤ (Fintype.card A)^S.card := by
  classical
  have h := Finset.card_le_card_of_injOn (s := matchRows f b S)
    (t := (univ : Finset (S → A))) (fun a j => f a j.val)
    (fun _ _ => Finset.mem_univ _) (by
      intro a ha a' ha' he
      apply hf
      funext j
      by_cases hj : j ∈ S
      · exact congrFun he ⟨j,hj⟩
      · exact ((Finset.mem_filter.mp ha).2 j hj).trans
          (((Finset.mem_filter.mp ha').2 j hj).symm))
  simpa [Fintype.card_fun] using h

theorem eligible_card {I J A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] (f : I → J → A) (hf : Function.Injective f)
    (B : Finset I) (S : Finset J) (d : ℕ) (hB : B.card ≤ d) :
    (eligible f B S).card ≤ d*(Fintype.card A)^S.card := by
  classical
  unfold eligible
  calc
    _ ≤ ∑ b ∈ B, (matchRows f b S).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ B, (Fintype.card A)^S.card :=
      Finset.sum_le_sum (fun b _ => matchRows_card f hf b S)
    _ = B.card*(Fintype.card A)^S.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hB

theorem shortSupports_card {I : Type*} [DecidableEq I]
    (R : Finset I) (d n : ℕ) (hR : R.card ≤ n) :
    (shortSupports R d).card ≤ ∑ u ∈ Icc 1 d, n.choose u := by
  classical
  unfold shortSupports
  calc
    _ ≤ ∑ u ∈ Icc 1 d, (R.powersetCard u).card := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u _
      rw [Finset.card_powersetCard]
      exact Nat.choose_le_choose u hR

theorem primitive_fiber_bound {I J A G : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype A] [AddCommGroup G]
    (f : I → J → A) (hf : Function.Injective f) (g : I → G)
    (h₂ : ∀ x : G,x+x=0)
    (hlocal : ∀ E : Finset I, IsMinimalZeroCircuit g E →
      (varying f E).card+2 ≤ E.card) (d : ℕ) (z : G) :
    (primitiveFiber g d z).card ≤ Kbound (Fintype.card J) (Fintype.card A) d := by
  classical
  let F := primitiveFiber g d z
  by_cases hz : z = 0
  · have hsub : F ⊆ ({∅} : Finset (Finset I)) := by
      intro U hU
      have hu := (Finset.mem_filter.mp hU).2
      have he : U = ∅ := by
        by_contra hn
        exact hu.1 U (Finset.Subset.refl U) (Finset.nonempty_iff_ne_empty.mpr hn)
          (hu.2.2.trans hz)
      simpa [he]
    exact (Finset.card_le_card hsub).trans (by simp [Kbound])
  by_cases hF : F.Nonempty
  · obtain ⟨B,hBF⟩ := hF
    have hB := (Finset.mem_filter.mp hBF).2
    let N := min (Fintype.card J) (2*d-2)
    let family (j : ℕ) := ((univ : Finset J).powersetCard j).biUnion
      (fun S => shortSupports (eligible f B S) d)
    have hc : F ⊆ (range (N+1)).biUnion family := by
      intro U hUF
      have hU := (Finset.mem_filter.mp hUF).2
      obtain ⟨S,hS,hmatch⟩ := primitive_pair_cover f g h₂ hlocal U B d
        hU.2.1 hB.2.1 hU.1 hB.1 (hU.2.2.trans hB.2.2.symm)
      have hSj : S.card ≤ N := le_min
        (by simpa using Finset.card_le_card (Finset.subset_univ S)) hS
      apply Finset.mem_biUnion.mpr
      refine ⟨S.card,Finset.mem_range.mpr (by omega),?_⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩,?_⟩
      unfold shortSupports
      apply Finset.mem_biUnion.mpr
      have hu0 : 0 < U.card := by
        by_contra! hn
        have he : U = ∅ := Finset.card_eq_zero.mp (by omega)
        apply hz
        simpa [he] using hU.2.2.symm
      refine ⟨U.card,Finset.mem_Icc.mpr ⟨by omega,hU.2.1⟩,?_⟩
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_,rfl⟩
      intro a ha
      obtain ⟨b,hb,hab⟩ := hmatch a ha
      apply Finset.mem_biUnion.mpr
      refine ⟨b,hb,?_⟩
      letI : DecidablePred (fun a : I => ∀ j ∉ S, f a j = f b j) :=
        fun _ => Classical.propDecidable _
      change a ∈ (univ : Finset I).filter (fun a => ∀ j ∉ S, f a j = f b j)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩
    have hfamily (j : ℕ) : (family j).card ≤ (Fintype.card J).choose j *
        ∑ u ∈ Icc 1 d, (d*(Fintype.card A)^j).choose u := by
      unfold family
      calc
        _ ≤ ∑ S ∈ (univ : Finset J).powersetCard j,
            (shortSupports (eligible f B S) d).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ (univ : Finset J).powersetCard j,
            ∑ u ∈ Icc 1 d, (d*(Fintype.card A)^j).choose u := by
          apply Finset.sum_le_sum
          intro S hS
          have hSc := (Finset.mem_powersetCard.mp hS).2
          apply shortSupports_card
          rw [← hSc]
          exact eligible_card f hf B S d hB.2.1
        _ = _ := by simp [Finset.card_powersetCard,Nat.mul_comm]
    have hh : F.card ≤ ∑ j ∈ range (N+1), (Fintype.card J).choose j *
        ∑ u ∈ Icc 1 d, (d*(Fintype.card A)^j).choose u := by
      calc
        _ ≤ ((range (N+1)).biUnion family).card := Finset.card_le_card hc
        _ ≤ ∑ j ∈ range (N+1),(family j).card := Finset.card_biUnion_le
        _ ≤ _ := Finset.sum_le_sum (fun j _ => hfamily j)
    exact hh.trans (le_max_right _ _)
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change F.card ≤ _
    simp [he]

end Nightfall.TensorCharacterV12.FiberCount
