import SplitLower

namespace Nightfall.BinaryCharacterV1
open Finset
open Nightfall.StructuralInformation.TensorMinimalZeroCircuit
open Nightfall.StructuralInformation.TensorSymmetricDifferenceXor
open scoped BigOperators
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-- Stronger form of the recovered circuit partition: actual finset of
pairwise disjoint blocks, obtained by the same minimal-circuit peeling. -/
theorem circuit_partition (a : I → V) (D : Finset I) (hz : frequency a D=0) :
    ∃ C : Finset (Finset I),
      (∀ E∈C, IsMinimalZeroCircuit a E) ∧
      (∀ E∈C,∀ F∈C,E≠F→Disjoint E F) ∧
      C.biUnion id=D := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hD : D=∅
    · subst D; exact ⟨∅,by simp,by simp,by simp⟩
    obtain ⟨E,hED,hE,hrest,hproper⟩ := remove_minimal_circuit_preserves_zero a D
      (Finset.nonempty_iff_ne_empty.mpr hD) hz
    obtain ⟨C,hC,hdis,hunion⟩ := ih (D\E) hproper hrest
    have hsub (F : Finset I) (hF : F∈C) : F⊆D\E := by
      intro i hi
      rw [← hunion]
      exact Finset.mem_biUnion.mpr ⟨F,hF,hi⟩
    have hd (F : Finset I) (hF : F∈C) : Disjoint E F := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.mem_sdiff.mp (hsub F hF hj)).2 hi
    refine ⟨insert E C,?_,?_,?_⟩
    · intro F hF
      rcases Finset.mem_insert.mp hF with rfl|hF
      · exact hE
      · exact hC F hF
    · intro F hF G hG hn
      rcases Finset.mem_insert.mp hF with rfl|hF <;>
        rcases Finset.mem_insert.mp hG with rfl|hG
      · exact False.elim (hn rfl)
      · exact hd G hG
      · exact (hd F hF).symm
      · exact hdis F hF G hG hn
    · rw [Finset.biUnion_insert,hunion]
      ext i
      simp only [Finset.mem_union,Finset.mem_sdiff]
      constructor
      · rintro (hi|hi)
        · exact hED hi
        · exact hi.1
      · intro hi
        by_cases he : i∈E
        · exact Or.inl he
        · exact Or.inr ⟨hi,he⟩

/-- For an actual disjoint circuit partition every row belongs to one
and only one circuit. -/
theorem block_unique (C : Finset (Finset I))
    (hdis : ∀ E∈C,∀ F∈C,E≠F→Disjoint E F)
    (E F : Finset I) (hE : E∈C) (hF : F∈C) (i : I) (hi : i∈E) (hj : i∈F) : E=F := by
  by_contra h
  exact Finset.disjoint_left.mp (hdis E hE F hF h) hi hj

theorem partition_inter_card (C : Finset (Finset I)) (B : Finset I)
    (hd : ∀ E∈C,∀ F∈C,E≠F→Disjoint E F) :
    (∑ E∈C,(E∩B).card) ≤ B.card := by
  classical
  have hcard : (C.biUnion (fun E=>E∩B)).card = ∑ E∈C,(E∩B).card := by
    apply Finset.card_biUnion
    intro E hE F hF hEF
    exact (hd E hE F hF hEF).mono Finset.inter_subset_left Finset.inter_subset_left
  rw [← hcard]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨E,hE,hiE⟩ := Finset.mem_biUnion.mp hi
  exact (Finset.mem_inter.mp hiE).2

theorem partition_card (C : Finset (Finset I))
    (hd : ∀ E∈C,∀ F∈C,E≠F→Disjoint E F) :
    (C.biUnion id).card=∑ E∈C,E.card := by
  apply Finset.card_biUnion
  exact hd

variable {q L : ℕ}

def referenceSites (rows : I → PureRow q L) (B : Finset I)
    (C : Finset (Finset I)) : Finset (Fin L) :=
  C.biUnion (fun E=>varying rows (E∩B))

def allCircuitSites (rows : I → PureRow q L) (C : Finset (Finset I)) : Finset (Fin L) :=
  C.biUnion (varying rows)

theorem varying_mono (rows : I → PureRow q L) {A B : Finset I} (h : A⊆B) :
    varying rows A⊆varying rows B := by
  intro j hj
  obtain ⟨_,i,hi,k,hk,hne⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,h hi,k,h hk,hne⟩

theorem referenceSites_subset (rows : I → PureRow q L) (B : Finset I)
    (C : Finset (Finset I)) : referenceSites rows B C⊆allCircuitSites rows C := by
  intro j hj
  obtain ⟨E,hE,hjE⟩ := Finset.mem_biUnion.mp hj
  exact Finset.mem_biUnion.mpr ⟨E,hE,varying_mono rows Finset.inter_subset_left hjE⟩

/-- Sharp localization for a single pair of independent supports.
The extra set is the part of the full circuit-site union not already
determined by the reference partition. -/
theorem anchored_pair_cover (rows : I → PureRow q L)
    (A B : Finset I) (d : ℕ) (hA : A.card≤d) (hB : B.card≤d)
    (hpA : primitive (fun i=>pureTensor (rows i)) A)
    (hpB : primitive (fun i=>pureTensor (rows i)) B)
    (heq : frequency (fun i=>pureTensor (rows i)) A =
       frequency (fun i=>pureTensor (rows i)) B) :
    ∃ C : Finset (Finset I),
      (∀ E∈C,IsMinimalZeroCircuit (fun i=>pureTensor (rows i)) E) ∧
      (∀ E∈C,∀ F∈C,E≠F→Disjoint E F) ∧
      C.biUnion id=(A\B)∪(B\A) ∧
      ((allCircuitSites rows C)\(referenceSites rows B C)).card≤d-1 ∧
      (allCircuitSites rows C).card≤2*d-2 ∧
      ∀ a∈A,∃ b∈B,∀ j∉allCircuitSites rows C, rows a j=rows b j := by
  classical
  let g := fun i=>pureTensor (rows i)
  let D := (A\B)∪(B\A)
  have hz : frequency g D=0 := equal_sums_imply_zero_symmetric_difference two_add_zero A B g heq
  obtain ⟨C,hC,hdis,hunion⟩ := circuit_partition g D hz
  have hsub (E : Finset I) (hE : E∈C) : E⊆D := by
    intro i hi
    rw [← hunion]
    exact Finset.mem_biUnion.mpr ⟨E,hE,hi⟩
  have hcrossA (E : Finset I) (hE : E∈C) : (E∩A).Nonempty := by
    by_contra hn
    have hEB : E⊆B := by
      intro i hi
      rcases Finset.mem_union.mp (hsub E hE hi) with ha|hb
      · exact False.elim (hn ⟨i,Finset.mem_inter.mpr ⟨hi,(Finset.mem_sdiff.mp ha).1⟩⟩)
      · exact (Finset.mem_sdiff.mp hb).1
    exact (primitive_iff_no_zero g B).mp hpB E hEB (hC E hE).1 (hC E hE).2.1
  have hcrossB (E : Finset I) (hE : E∈C) : (E∩B).Nonempty := by
    by_contra hn
    have hEA : E⊆A := by
      intro i hi
      rcases Finset.mem_union.mp (hsub E hE hi) with ha|hb
      · exact (Finset.mem_sdiff.mp ha).1
      · exact False.elim (hn ⟨i,Finset.mem_inter.mpr ⟨hi,(Finset.mem_sdiff.mp hb).1⟩⟩)
    exact (primitive_iff_no_zero g A).mp hpA E hEA (hC E hE).1 (hC E hE).2.1
  have hproper (E : Finset I) (hE : E∈C) : E∩B⊂E := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.inter_subset_left,?_⟩
    intro he
    obtain ⟨i,hi⟩ := hcrossA E hE
    have hiE := (Finset.mem_inter.mp hi).1
    have hiA := (Finset.mem_inter.mp hi).2
    have hiB := (Finset.mem_inter.mp (he.symm ▸ hiE)).2
    rcases Finset.mem_union.mp (hsub E hE hiE) with hx|hx
    · exact (Finset.mem_sdiff.mp hx).2 hiB
    · exact (Finset.mem_sdiff.mp hx).2 hiA
  have hsplit (E : Finset I) (hE : E∈C) : (E∩A).card+(E∩B).card=E.card := by
    have hd : Disjoint (E∩A) (E∩B) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      rcases Finset.mem_union.mp (hsub E hE (Finset.mem_inter.mp hi).1) with hh|hh
      · exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_inter.mp hj).2
      · exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_inter.mp hi).2
    have he : (E∩A)∪(E∩B)=E := by
      ext i
      simp only [Finset.mem_union,Finset.mem_inter]
      constructor
      · tauto
      · intro hi
        rcases Finset.mem_union.mp (hsub E hE hi) with hh|hh
        · exact Or.inl ⟨hi,(Finset.mem_sdiff.mp hh).1⟩
        · exact Or.inr ⟨hi,(Finset.mem_sdiff.mp hh).1⟩
    have hh := Finset.card_union_of_disjoint hd
    rwa [he] at hh
  refine ⟨C,hC,hdis,hunion,?_,?_,?_⟩
  · by_cases hne : C.Nonempty
    · let extra := fun E : Finset I=>varying rows E\varying rows (E∩B)
      have hs : allCircuitSites rows C\referenceSites rows B C⊆C.biUnion extra := by
        intro j hj
        obtain ⟨E,hE,hjE⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hj).1
        refine Finset.mem_biUnion.mpr ⟨E,hE,Finset.mem_sdiff.mpr ⟨hjE,?_⟩⟩
        intro h
        exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_biUnion.mpr ⟨E,hE,h⟩)
      have hper (E : Finset I) (hE : E∈C) : (extra E).card+1≤(E∩A).card := by
        have h := actual_anchored_locality rows E (E∩B) (hC E hE) (hcrossB E hE) (hproper E hE)
        have hc := hsplit E hE
        have hpos := Finset.card_pos.mpr (hcrossA E hE)
        dsimp [extra]
        omega
      exact (Finset.card_le_card hs).trans (extra_site_union_bound C extra
        (fun E=>(E∩A).card) d hne hper ((partition_inter_card C A hdis).trans hA))
    · have he : C=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [he,allCircuitSites]
  · by_cases hne : C.Nonempty
    · have hs : (allCircuitSites rows C).card≤∑ E∈C,(varying rows E).card := Finset.card_biUnion_le
      have hl := Finset.sum_le_sum (fun E hE=>actual_circuit_locality rows E (hC E hE))
      simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hl
      have hcard := partition_card C hdis
      rw [hunion] at hcard
      have hd := Finset.card_union_le (A\B) (B\A)
      have hca := Finset.card_le_card (s:=A\B) (t:=A) Finset.sdiff_subset
      have hcb := Finset.card_le_card (s:=B\A) (t:=B) Finset.sdiff_subset
      have hp := Finset.card_pos.mpr hne
      omega
    · have he : C=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [he,allCircuitSites]
  · intro i hi
    by_cases h : i∈B
    · exact ⟨i,h,fun _ _=>rfl⟩
    · have hiD : i∈D := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hi,h⟩))
      rw [← hunion] at hiD
      obtain ⟨E,hE,hiE⟩ := Finset.mem_biUnion.mp hiD
      obtain ⟨b,hb⟩ := hcrossB E hE
      refine ⟨b,(Finset.mem_inter.mp hb).2,fun j hj=>?_⟩
      by_contra hn
      apply hj
      exact Finset.mem_biUnion.mpr ⟨E,hE,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,i,hiE,b,(Finset.mem_inter.mp hb).1,hn⟩⟩

end
end Nightfall.BinaryCharacterV1
