import AnchoredGeometry

namespace Nightfall.BinaryCharacterV1
open Finset
open Nightfall.TensorCharacterV12.Wave4
open Nightfall.TensorCharacterV12.SourceGeometry
open Nightfall.StructuralInformation.TensorMinimalZeroCircuit
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {q L : ℕ}

theorem pureTensor_nonzero (a : PureRow q L) : pureTensor a ≠ 0 := by
  classical
  choose x hx using fun j : Fin L => nonzero_coordinate (a j).val (a j).property
  intro h
  have he := congrFun h x
  simp [pureTensor,hx] at he

theorem pureTensor_injective : Function.Injective (pureTensor (q:=q) (L:=L)) := by
  classical
  intro a b hab
  choose x hx using fun j : Fin L => nonzero_coordinate (a j).val (a j).property
  have hprod : (∏ j : Fin L,(b j).val (x j))=1 := by
    have h := congrFun hab x
    simpa [pureTensor,hx] using h.symm
  have hb (j : Fin L) : (b j).val (x j)=1 := by
    rcases bit_cases ((b j).val (x j)) with h|h
    · have hz := Finset.prod_eq_zero (Finset.mem_univ j) h
      rw [hz] at hprod
      exact False.elim (zero_ne_one hprod)
    · exact h
  funext j
  apply Subtype.ext
  funext y
  have h := congrFun hab (Function.update x j y)
  have hval (r : PureRow q L) (hr : ∀ k, (r k).val (x k)=1) :
      pureTensor r (Function.update x j y)=(r j).val y := by
    unfold pureTensor
    rw [← Finset.mul_prod_erase (f:=fun k => (r k).val (Function.update x j y k)) (Finset.mem_univ j)]
    have hp : (∏ k ∈ (univ : Finset (Fin L)).erase j,
        (r k).val (Function.update x j y k))=1 := by
      apply Finset.prod_eq_one
      intro k hk
      rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      exact hr k
    simp [hp]
  rwa [hval a hx,hval b hb] at h

theorem circuit_connected (rows : I → PureRow q L) (E : Finset I)
    (hE : IsMinimalZeroCircuit (fun i => pureTensor (rows i)) E) :
    Connected (fun i : E => pureTensor (rows i.val)) := by
  classical
  apply minimal_relation_connected
  · rw [Finset.sum_coe_sort]
    exact hE.2.1
  · intro A ha hpr hzA
    let e : E ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
    have hsub : A.map e ⊆ E := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact j.property
    have hc : A.card < E.card := by
      have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ A,hpr⟩)
      simpa using h
    have hproper : A.map e ⊂ E := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hsub,?_⟩
      intro he
      have hh := congrArg Finset.card he
      simp at hh
      omega
    obtain ⟨i,hi⟩ := ha
    apply hE.2.2 (A.map e) hproper ⟨e i,Finset.mem_map.mpr ⟨i,hi,rfl⟩⟩
    rw [Finset.sum_map]
    exact hzA

theorem circuit_rank_upper (rows : I → PureRow q L) (E : Finset I)
    (hE : IsMinimalZeroCircuit (fun i => pureTensor (rows i)) E) :
    rowRank (fun i : E => pureTensor (rows i.val)) + 1 ≤ E.card := by
  have hnot := no_singleton_zero_circuit (fun i => pureTensor (rows i))
    (fun i => pureTensor_nonzero (rows i)) E hE
  have hp := Finset.card_pos.mpr hE.1
  have hcard : 1 < Fintype.card E := by rw [Fintype.card_coe]; omega
  have h := connected_rank_strict (fun i : E => pureTensor (rows i.val))
    (circuit_connected rows E hE) hcard
  rw [Fintype.card_coe] at h
  omega

theorem proper_circuit_part_primitive (rows : I → PureRow q L) (E B : Finset I)
    (hE : IsMinimalZeroCircuit (fun i => pureTensor (rows i)) E) (hB : B ⊂ E) :
    primitive (fun i => pureTensor (rows i)) B := by
  apply (primitive_iff_no_zero _ _).2
  intro S hS hn
  exact hE.2.2 S (hS.trans_ssubset hB) hn

/-- Rank of a partial tensor over the reference varying sites is at
least the cardinality of the independent reference family. -/
theorem anchored_prefix_rank (rows : I → PureRow q L) (E B : Finset I)
    (hBE : B ⊆ E) (hB : B.Nonempty)
    (hprim : primitive (fun i => pureTensor (rows i)) B) :
    B.card ≤ rowRank (partialTensor (fun i : E => rows i.val) (varying rows B)) := by
  classical
  let F := varying rows B
  obtain ⟨b,hb⟩ := hB
  have hconstant (i : B) (j : Fin L) (hj : j ∉ F) : rows i.val j = rows b j := by
    by_contra hne
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.val,i.property,b,hb,hne⟩)
  have hfull (i : B) (x : Fin L → Fin q) :
      pureTensor (rows i.val) x =
        partialTensor rows F i.val x * (∏ j ∈ univ \ F,(rows b j).val (x j)) := by
    unfold pureTensor partialTensor
    rw [← Finset.prod_sdiff (f:=fun j => (rows i.val j).val (x j)) (Finset.subset_univ F)]
    have he : (∏ j ∈ univ \ F,(rows i.val j).val (x j)) =
        ∏ j ∈ univ \ F,(rows b j).val (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [hconstant i j (Finset.mem_sdiff.mp hj).2]
    rw [he,mul_comm]
  have hli : LinearIndependent F2 (fun i : B => partialTensor rows F i.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    apply (Fintype.linearIndependent_iff.mp ((primitive_iff_independent _ _).mp hprim)) c
    funext x
    have h := congrFun hc x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h ⊢
    simp_rw [hfull]
    rw [← Finset.sum_mul]
    simpa [mul_assoc] using congrArg (fun t : F2 => t*(∏ j ∈ univ \ F,(rows b j).val (x j))) h
  have hsub : Submodule.span F2 (Set.range (fun i : B => partialTensor rows F i.val)) ≤
      Submodule.span F2 (Set.range (partialTensor (fun i : E => rows i.val) F)) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨i.val,hBE i.property⟩,rfl⟩
  have hh := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hli,Fintype.card_coe] at hh
  exact hh

theorem varying_subtype (rows : I → PureRow q L) (E : Finset I) (F : Finset (Fin L)) :
    (varying rows E \ F) =
      (univ \ F).filter (fun j => ∃ i k : E, rows i.val j ≠ rows k.val j) := by
  classical
  ext j
  simp only [varying,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,hi,k,hk,hne⟩,hj⟩
    exact ⟨hj,⟨⟨i,hi⟩,⟨k,hk⟩,hne⟩⟩
  · rintro ⟨hj,i,k,hne⟩
    exact ⟨⟨i.val,i.property,k.val,k.property,hne⟩,hj⟩

/-- Lemma 4.1 anchored locality for actual binary tensor circuits.
No assumed per-circuit varying-site bound or fixed site order. -/
theorem actual_anchored_locality (rows : I → PureRow q L) (E B : Finset I)
    (hE : IsMinimalZeroCircuit (fun i => pureTensor (rows i)) E)
    (hB : B.Nonempty) (hBE : B ⊂ E) :
    (varying rows E \ varying rows B).card ≤ E.card-B.card-1 := by
  have hcharge := partialRank_complement (fun i : E => rows i.val)
    (circuit_connected rows E hE) (varying rows B)
  rw [← varying_subtype rows E (varying rows B)] at hcharge
  have hstart := anchored_prefix_rank rows E B hBE.subset hB
    (proper_circuit_part_primitive rows E B hE hBE)
  have hend := circuit_rank_upper rows E hE
  omega

/-- The non-anchored connected bound is the same charge with empty
prefix. It applies to all connected pure-row families. -/
theorem connected_varying_bound (rows : I → PureRow q L)
    (hcon : Connected (fun i => pureTensor (rows i))) [Nonempty I] :
    (varying rows (univ : Finset I)).card + 1 ≤
      rowRank (fun i => pureTensor (rows i)) := by
  classical
  have h := partialRank_complement rows hcon ∅
  have hinit : rowRank (partialTensor rows ∅) = 1 := by
    unfold rowRank
    have he : Set.range (partialTensor rows ∅) = {fun _ : Fin L → Fin q => (1:F2)} := by
      ext z
      simp [partialTensor]
    rw [he]
    apply finrank_span_singleton
    intro hzero
    haveI : Nonempty (Fin L → Fin q) := by
      -- If the coordinate domain is empty, a nonzero pure row cannot exist.
      let i : I := Classical.choice inferInstance
      exact ⟨fun j => Classical.choose (nonzero_coordinate (rows i j).val (rows i j).property)⟩
    have x := Classical.choice (inferInstance : Nonempty (Fin L → Fin q))
    exact one_ne_zero (congrFun hzero x)
  have hv : (varying rows (univ : Finset I)) =
      univ.filter (fun j => ∃ i k,rows i j ≠ rows k j) := by
    ext j; simp [varying]
  simpa [hinit,hv] using h

theorem actual_circuit_locality (rows : I → PureRow q L) (E : Finset I)
    (hE : IsMinimalZeroCircuit (fun i => pureTensor (rows i)) E) :
    (varying rows E).card+2≤E.card := by
  classical
  haveI : Nonempty E := by obtain ⟨i,hi⟩ := hE.1; exact ⟨⟨i,hi⟩⟩
  have h := connected_varying_bound (fun i : E => rows i.val) (circuit_connected rows E hE)
  have he : varying (fun i : E => rows i.val) (univ : Finset E) = varying rows E := by
    ext j
    simp only [varying,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,k,hne⟩
      exact ⟨i.val,i.property,k.val,k.property,hne⟩
    · rintro ⟨i,hi,k,hk,hne⟩
      exact ⟨⟨i,hi⟩,⟨k,hk⟩,hne⟩
  rw [he] at h
  have hr := circuit_rank_upper rows E hE
  omega

end
end Nightfall.BinaryCharacterV1
