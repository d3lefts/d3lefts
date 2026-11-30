import SourceGeometry
import FiberCount

namespace Nightfall.TensorCharacterV21
open Finset
open Nightfall.TensorCharacterV12.Wave4
open Nightfall.TensorCharacterV12.SourceGeometry
open Nightfall.TensorCharacterV12.FiberCount
open Nightfall.StructuralInformation.TensorMinimalZeroCircuit
set_option maxHeartbeats 20000000

theorem prefix_restrict {I J K : Type*}
    (f : I → ℕ → K → F2) (e : J → I) (n : ℕ) (i : J) :
    prefixTensor (fun j => f (e j)) n i = prefixTensor f n (e i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext z
    change prefixTensor (fun j => f (e j)) n i z.1 * f (e i) n z.2 =
      prefixTensor f n (e i) z.1 * f (e i) n z.2
    rw [ih]

theorem mem_varying_iff {I J A : Type*} [Fintype J] [DecidableEq J]
    (f : I → J → A) (E : Finset I) (j : J) :
    j ∈ varying f E ↔ ∃ a ∈ E, ∃ b ∈ E, f a j ≠ f b j := by
  classical
  simp [varying]

theorem actual_circuit_sites {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ) (hb : ∀ i j, f i j ≠ 0)
    (E : Finset I) (hE : IsMinimalZeroCircuit (prefixTensor f L) E) :
    (varying (fun i (j : Fin L) => f i j.val) E).card + 2 ≤ E.card := by
  classical
  letI : Nonempty E := by
    obtain ⟨i,hi⟩ := hE.1
    exact ⟨⟨i,hi⟩⟩
  let e : E ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  have hnot := no_singleton_zero_circuit (prefixTensor f L)
    (fun i => prefix_tensor_nonzero f hb i L) E hE
  have hpos := Finset.card_pos.mpr hE.1
  have hc : 1 < Fintype.card E := by
    rw [Fintype.card_coe]
    omega
  have hz : (∑ i : E, prefixTensor (fun j : E => f j.val) L i) = 0 := by
    simp_rw [prefix_restrict f (fun j : E => j.val)]
    rw [Finset.sum_coe_sort]
    exact hE.2.1
  have hm (A : Finset E) (ha : A.Nonempty) (hpr : A ≠ univ) :
      (∑ i ∈ A, prefixTensor (fun j : E => f j.val) L i) ≠ 0 := by
    intro hzA
    have hsub : A.map e ⊆ E := by
      intro a ha
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp ha
      exact x.property
    have hcard : A.card < E.card := by
      have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ A,hpr⟩)
      simpa using h
    have hproper : A.map e ⊂ E := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
      intro he
      have h := congrArg Finset.card he
      simp at h
      omega
    obtain ⟨a,haA⟩ := ha
    have hn : (A.map e).Nonempty := ⟨e a,Finset.mem_map.mpr ⟨a,haA,rfl⟩⟩
    apply hE.2.2 (A.map e) hproper hn
    rw [Finset.sum_map]
    simpa only [prefix_restrict f (fun j : E => j.val),e,Function.Embedding.coeFn_mk] using hzA
  have h := minimal_circuit_locality (fun j : E => f j.val) L
    (fun i j => hb i.val j) hc hz hm
  let v : Fin L ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have he : (varying (fun i (j : Fin L) => f i j.val) E).map v =
      (range L).filter (Varying (fun j : E => f j.val)) := by
    ext j
    constructor
    · intro hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨a,ha,b,hb',hne⟩ := (mem_varying_iff _ E k).mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt,
        ⟨⟨a,ha⟩,⟨b,hb'⟩,hne⟩⟩
    · intro hj
      obtain ⟨hj,⟨a,b,hne⟩⟩ := Finset.mem_filter.mp hj
      let k : Fin L := ⟨j,Finset.mem_range.mp hj⟩
      exact Finset.mem_map.mpr ⟨k,(mem_varying_iff _ E k).mpr ⟨a.val,a.property,b.val,b.property,hne⟩,rfl⟩
  have hcard := congrArg Finset.card he
  rw [Finset.card_map] at hcard
  rw [Fintype.card_coe,← hcard] at h
  exact h

theorem primitive_fiber_bound {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ) (hb : ∀ i j, f i j ≠ 0)
    (hinj : Function.Injective (prefixTensor f L))
    (d : ℕ) (z : Coord K L → F2) :
    (primitiveFiber (prefixTensor f L) d z).card ≤ Kbound L (2^Fintype.card K-1) d := by
  classical
  let A := {a : K → F2 // a ≠ 0}
  let a : I → Fin L → A := fun i j => ⟨f i j.val,hb i j.val⟩
  have ha : Function.Injective a := by
    intro i j he
    apply hinj
    apply (prefix_tensor_unique f hb i j L).mpr
    intro k hk
    exact congrArg Subtype.val (congrFun he ⟨k,hk⟩)
  have h₂ (x : Coord K L → F2) : x+x=0 := by
    funext k
    change x k+x k=0
    generalize x k = y
    fin_cases y <;> decide
  have hloc (E : Finset I) (hE : IsMinimalZeroCircuit (prefixTensor f L) E) :
      (varying a E).card+2 ≤ E.card := by
    have h := actual_circuit_sites f L hb E hE
    have he : varying a E = varying (fun i (j : Fin L) => f i j.val) E := by
      ext j
      simp only [varying,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨i,hi,k,hk,hne⟩
        exact ⟨i,hi,k,hk,fun h => hne (Subtype.ext h)⟩
      · rintro ⟨i,hi,k,hk,hne⟩
        exact ⟨i,hi,k,hk,fun h => hne (congrArg Subtype.val h)⟩
    rwa [he]
  have h := Nightfall.TensorCharacterV12.FiberCount.primitive_fiber_bound
    a ha (prefixTensor f L) h₂ hloc d z
  have hA : Fintype.card A = 2^Fintype.card K-1 := by
    change Fintype.card {a : K → F2 // ¬ a = 0} = _
    rw [Fintype.card_subtype_compl (fun a : K → F2 => a = 0)]
    simp [Fintype.card_subtype_eq,Fintype.card_fun,ZMod.card]
  simpa only [Fintype.card_fin,hA] using h

end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.actual_circuit_sites
#print axioms Nightfall.TensorCharacterV21.primitive_fiber_bound
