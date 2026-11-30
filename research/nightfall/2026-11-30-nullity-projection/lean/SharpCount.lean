import AnchoredCover

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {q L : ℕ}

abbrev PartitionCode (d : ℕ) :=
  {R : Fin (d+1) → Fin (d+1) → Bool // Equivalence (fun i j=>R i j=true)}

def referenceIndex (B : Finset I) (d : ℕ) (hB : B.card≤d) : B ↪ Fin (d+1) :=
  ⟨fun i=>Fin.castLE (by omega) (B.equivFin i),by
    intro i j h
    apply B.equivFin.injective
    apply Fin.ext
    exact congrArg Fin.val h⟩

def dummyIndex (d : ℕ) : Fin (d+1) := ⟨d,by omega⟩

theorem referenceIndex_ne_dummy (B : Finset I) (d : ℕ) (hB : B.card≤d) (i : B) :
    referenceIndex B d hB i ≠ dummyIndex d := by
  intro h
  have he := congrArg Fin.val h
  change (B.equivFin i).val=d at he
  omega

def blockTag (C : Finset (Finset I)) (i : I) : Option (Finset I) :=
  if h : ∃ E∈C,i∈E then some (Classical.choose h) else none

theorem blockTag_eq_some (C : Finset (Finset I))
    (hdis : ∀ E∈C,∀ F∈C,E≠F→Disjoint E F)
    (E : Finset I) (hE : E∈C) (i : I) (hi : i∈E) :
    blockTag C i=some E := by
  unfold blockTag
  rw [dif_pos (show ∃ F∈C,i∈F from ⟨E,hE,hi⟩)]
  congr 1
  apply block_unique C hdis _ E
  · exact (Classical.choose_spec (show ∃ F∈C,i∈F from ⟨E,hE,hi⟩)).1
  · exact hE
  · exact (Classical.choose_spec (show ∃ F∈C,i∈F from ⟨E,hE,hi⟩)).2
  · exact hi

theorem blockTag_some_mem (C : Finset (Finset I)) (i : I) (E : Finset I)
    (h : blockTag C i=some E) : E∈C ∧ i∈E := by
  unfold blockTag at h
  split at h
  · rename_i hex
    have he : Classical.choose hex=E := Option.some.inj h
    simpa [he] using Classical.choose_spec hex
  · contradiction

def tagAt (B : Finset I) (d : ℕ) (hB : B.card≤d)
    (C : Finset (Finset I)) (k : Fin (d+1)) : Option (Finset I) :=
  if h : ∃ i : B,referenceIndex B d hB i=k then
    blockTag C (Classical.choose h).val
  else none

theorem tagAt_ref (B : Finset I) (d : ℕ) (hB : B.card≤d)
    (C : Finset (Finset I)) (i : B) :
    tagAt B d hB C (referenceIndex B d hB i)=blockTag C i.val := by
  unfold tagAt
  rw [dif_pos (show ∃ j : B, referenceIndex B d hB j=referenceIndex B d hB i from ⟨i,rfl⟩)]
  congr 2
  apply (referenceIndex B d hB).injective
  exact Classical.choose_spec (show ∃ j : B, referenceIndex B d hB j=referenceIndex B d hB i from ⟨i,rfl⟩)

theorem tagAt_dummy (B : Finset I) (d : ℕ) (hB : B.card≤d)
    (C : Finset (Finset I)) : tagAt B d hB C (dummyIndex d)=none := by
  unfold tagAt
  rw [dif_neg]
  push_neg
  exact referenceIndex_ne_dummy B d hB

def encodePartition (B : Finset I) (d : ℕ) (hB : B.card≤d)
    (C : Finset (Finset I)) : PartitionCode d :=
  ⟨fun i j=>decide (tagAt B d hB C i=tagAt B d hB C j),by
    constructor
    · intro i; simp
    · intro i j h
      simp only [decide_eq_true_eq] at h ⊢
      exact h.symm
    · intro i j k h1 h2
      simp only [decide_eq_true_eq] at h1 h2 ⊢
      exact h1.trans h2⟩

def decodeSites (rows : I → PureRow q L) (B : Finset I) (d : ℕ)
    (hB : B.card≤d) (P : PartitionCode d) : Finset (Fin L) :=
  univ.filter (fun j=>∃ b c : B,
    P.val (referenceIndex B d hB b) (referenceIndex B d hB c)=true ∧
    P.val (referenceIndex B d hB b) (dummyIndex d)=false ∧
    rows b.val j≠rows c.val j)

theorem decode_encode (rows : I → PureRow q L) (B : Finset I) (d : ℕ)
    (hB : B.card≤d) (C : Finset (Finset I))
    (hdis : ∀ E∈C,∀ F∈C,E≠F→Disjoint E F) :
    decodeSites rows B d hB (encodePartition B d hB C)=referenceSites rows B C := by
  classical
  ext j
  simp only [decodeSites,Finset.mem_filter,Finset.mem_univ,true_and,
    encodePartition,decide_eq_true_eq,decide_eq_false_iff_not,tagAt_ref,tagAt_dummy]
  constructor
  · rintro ⟨b,c,heq,hne,hvar⟩
    cases htag : blockTag C b.val with
    | none => exact False.elim (hne htag)
    | some E =>
      have hb := blockTag_some_mem C b.val E htag
      have hc := blockTag_some_mem C c.val E (heq.symm.trans htag)
      exact Finset.mem_biUnion.mpr ⟨E,hb.1,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,b.val,Finset.mem_inter.mpr ⟨hb.2,b.property⟩,
          c.val,Finset.mem_inter.mpr ⟨hc.2,c.property⟩,hvar⟩⟩
  · intro hj
    obtain ⟨E,hE,hjE⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨_,b,hb,c,hc,hvar⟩ := Finset.mem_filter.mp hjE
    have ht := blockTag_eq_some C hdis E hE b (Finset.mem_inter.mp hb).1
    have hu := blockTag_eq_some C hdis E hE c (Finset.mem_inter.mp hc).1
    exact ⟨⟨b,(Finset.mem_inter.mp hb).2⟩,⟨c,(Finset.mem_inter.mp hc).2⟩,
      ht.trans hu.symm,by simp [ht],hvar⟩

theorem factor_card (q : ℕ) : Fintype.card (Factor q)=2^q-1 := by
  classical
  change Fintype.card {v : Fin q → ZMod 2 // ¬v=0}=_
  rw [Fintype.card_subtype_compl (fun v : Fin q → ZMod 2=>v=0)]
  simp [Fintype.card_subtype_eq,Fintype.card_fun,ZMod.card]

/-- All supports of size at most d in an eligible finite row pool.
This includes the empty support (needed for the exact bound). -/
def shortAll (R : Finset I) (d : ℕ) : Finset (Finset I) :=
  (range (d+1)).biUnion (fun u=>R.powersetCard u)

theorem shortAll_card (R : Finset I) (d n : ℕ) (hR : R.card≤n) :
    (shortAll R d).card≤∑ u∈range (d+1),n.choose u := by
  classical
  unfold shortAll
  calc
    _ ≤ ∑ u∈range (d+1),(R.powersetCard u).card := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u _
      rw [Finset.card_powersetCard]
      exact Nat.choose_le_choose u hR

/-- Exact Bell(d+1) times binomial site-count bound, not an exponent-only
surrogate. All three finite cover factors are constructed from A and B. -/
theorem tensor_fiber_upper (rows : I → PureRow q L) (hinj : Function.Injective rows)
    (hq : 2≤q) (hL : 1≤L) (hd : 1≤d) :
    K (fun i=>pureTensor (rows i)) d≤tensorFiberUpper q L d := by
  classical
  let a := fun i=>pureTensor (rows i)
  let b := 2^q-1
  let N := min L (d-1)
  let M := d*b^(2*d-2)
  have hBpos : 1≤b := by
    dsimp [b]
    have hpow : 2^2≤2^q := Nat.pow_le_pow_right (by decide) hq
    omega
  let Hs : Finset (Finset (Fin L)) :=
    (range (N+1)).biUnion (fun j=>(univ : Finset (Fin L)).powersetCard j)
  have hHs : Hs.card≤∑ j∈range (N+1),L.choose j := by
    calc
      _ ≤ ∑ j∈range (N+1),((univ : Finset (Fin L)).powersetCard j).card := Finset.card_biUnion_le
      _ = _ := by simp [Finset.card_powersetCard]
  haveI : Fintype (PartitionCode d) := Fintype.ofFinite _
  have hBell : Fintype.card (PartitionCode d)=bellNumber (d+1) := by
    rw [bellNumber,Nat.card_eq_fintype_card]
  unfold K
  apply Finset.sup_le
  intro f _
  let F := fiber a d f
  by_cases hF : F.Nonempty
  · obtain ⟨B,hBF⟩ := hF
    obtain ⟨hB,hprimB,hfreqB⟩ := (Finset.mem_filter.mp hBF).2
    let pool (P : PartitionCode d) (H : Finset (Fin L)) :=
      let J := decodeSites rows B d hB P∪H
      if J.card≤2*d-2 then
        shortAll (Nightfall.TensorCharacterV12.FiberCount.eligible rows B J) d
      else ∅
    let cover := (univ : Finset (PartitionCode d)).biUnion (fun P=>Hs.biUnion (pool P))
    have hcover : F⊆cover := by
      intro A hAF
      have hA := (Finset.mem_filter.mp hAF).2
      obtain ⟨C,hC,hdis,hunion,hExtra,hTotal,hmatch⟩ :=
        anchored_pair_cover rows A B d hA.1 hB hA.2.1 hprimB
          (hA.2.2.trans hfreqB.symm)
      let P := encodePartition B d hB C
      let H := allCircuitSites rows C\referenceSites rows B C
      have hH : H∈Hs := by
        have hsize : H.card≤N := le_min (by simpa using Finset.card_le_card (Finset.subset_univ H)) hExtra
        exact Finset.mem_biUnion.mpr ⟨H.card,Finset.mem_range.mpr (by omega),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
      have hJ : decodeSites rows B d hB P∪H=allCircuitSites rows C := by
        rw [show P=encodePartition B d hB C from rfl,decode_encode rows B d hB C hdis]
        ext j
        have hs := referenceSites_subset rows B C
        simp only [H,Finset.mem_union,Finset.mem_sdiff]
        constructor
        · rintro (h|h)
          · exact hs h
          · exact h.1
        · intro h
          by_cases hr : j∈referenceSites rows B C
          · exact Or.inl hr
          · exact Or.inr ⟨h,hr⟩
      refine Finset.mem_biUnion.mpr ⟨P,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨H,hH,?_⟩⟩
      simp only [pool,hJ,if_pos hTotal,shortAll]
      refine Finset.mem_biUnion.mpr ⟨A.card,Finset.mem_range.mpr (by omega),Finset.mem_powersetCard.mpr ⟨?_,rfl⟩⟩
      intro i hi
      obtain ⟨k,hk,hm⟩ := hmatch i hi
      apply Finset.mem_biUnion.mpr
      refine ⟨k,hk,?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩
    have hpool (P : PartitionCode d) (H : Finset (Fin L)) :
        (pool P H).card≤∑ u∈range (d+1),M.choose u := by
      dsimp [pool]
      split
      · rename_i h
        apply shortAll_card
        have he := Nightfall.TensorCharacterV12.FiberCount.eligible_card rows hinj B
          (decodeSites rows B d hB P∪H) d hB
        rw [factor_card] at he
        exact he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hBpos h))
      · simp
    have hh : F.card≤Fintype.card (PartitionCode d)*Hs.card*
        (∑ u∈range (d+1),M.choose u) := by
      calc
        _ ≤ cover.card := Finset.card_le_card hcover
        _ ≤ ∑ P : PartitionCode d,(Hs.biUnion (pool P)).card := Finset.card_biUnion_le
        _ ≤ ∑ P : PartitionCode d,∑ H∈Hs,(∑ u∈range (d+1),M.choose u) := by
          apply Finset.sum_le_sum
          intro P _
          exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun H _=>hpool P H))
        _ = _ := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [hBell] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hHs))
  · have he : F=∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change F.card≤_
    simp [he]

end
end Nightfall.BinaryCharacterV1
