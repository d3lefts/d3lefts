import PatternCount

namespace Nightfall.TC31
open Finset
open Nightfall.TC21
noncomputable section
set_option maxHeartbeats 30000000

/-- The Bell number, literally counting partitions of a labelled n-set. -/
def bell (n : ℕ) : ℕ :=
  ((refPatterns (univ : Finset (Fin n))).filter
    (fun P => P.biUnion id = univ)).card

theorem bell_pos (n : ℕ) (hn : 0 < n) : 1 ≤ bell n := by
  classical
  let P : Finset (Finset (Fin n)) := {univ}
  have h : P ∈ (refPatterns (univ : Finset (Fin n))).filter
    (fun P => P.biUnion id = univ) := by
    apply Finset.mem_filter.mpr
    refine ⟨(mem_refPatterns _ _).mpr ?_,?_⟩
    · constructor
      · intro C hC
        have hc : C = univ := by simpa [P] using hC
        subst C
        exact ⟨⟨⟨0,hn⟩,Finset.mem_univ _⟩,Finset.Subset.refl _⟩
      · intro C hC D hD hne
        have hc : C = univ := by simpa [P] using hC
        have hd : D = univ := by simpa [P] using hD
        exact False.elim (hne (hc.trans hd.symm))
    · simp [P]
  unfold bell
  exact Finset.card_pos.mpr ⟨P,h⟩

theorem refPatterns_card_bell {I : Type*} [DecidableEq I] (B : Finset I) (d : ℕ) (hB : B.card≤d) :
    (refPatterns B).card ≤ bell (d+1) := by
  classical
  let e : B ↪ Fin (d+1) :=
    ⟨fun i => (Fin.castLE (by simpa using hB) (Fintype.equivFin B i) : Fin d).succ,
      fun i j h => (Fintype.equivFin B).injective (Fin.ext (by
        have hh := congrArg Fin.val h
        simp at hh
        omega))⟩
  let a : I → Fin (d+1) := fun i => if hi : i∈B then e ⟨i,hi⟩ else 0
  have ha : Set.InjOn a (↑B : Set I) := by
    intro i hi j hj h
    have hi' : i∈B := hi
    have hj' : j∈B := hj
    simp only [a,dif_pos hi',dif_pos hj'] at h
    exact congrArg Subtype.val (e.injective h)
  let mapP : Finset (Finset I) → Finset (Finset (Fin (d+1))) :=
    fun P => P.image (fun C => C.image a)
  have hmap (P : Finset (Finset I)) (hP : RefPattern B P) :
      RefPattern (univ : Finset (Fin (d+1))) (mapP P) := by
    constructor
    · intro C hC
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
      exact ⟨(hP.1 D hD).1.image a,Finset.subset_univ _⟩
    · intro C hC D hD hne
      obtain ⟨C',hC',rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨D',hD',rfl⟩ := Finset.mem_image.mp hD
      apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hj
      have hxy := ha ((hP.1 D' hD').2 hy) ((hP.1 C' hC').2 hx) he
      subst y
      exact Finset.disjoint_left.mp (hP.2 C' hC' D' hD'
        (fun h => hne (congrArg (fun E => E.image a) h))) hx hy
  have himage (C D : Finset I) (hC : C⊆B) (hD : D⊆B)
      (he : C.image a=D.image a) : C=D := by
    ext i
    constructor
    · intro hi
      have hm : a i∈D.image a := he ▸ Finset.mem_image.mpr ⟨i,hi,rfl⟩
      obtain ⟨j,hj,h⟩ := Finset.mem_image.mp hm
      have := ha (hD hj) (hC hi) h
      rwa [this] at hj
    · intro hi
      have hm : a i∈C.image a := he.symm ▸ Finset.mem_image.mpr ⟨i,hi,rfl⟩
      obtain ⟨j,hj,h⟩ := Finset.mem_image.mp hm
      have := ha (hC hj) (hD hi) h
      rwa [this] at hj
  have hinj (P Q : Finset (Finset I)) (hP : RefPattern B P) (hQ : RefPattern B Q)
      (he : mapP P=mapP Q) : P=Q := by
    ext C
    constructor
    · intro hC
      have hm : C.image a∈mapP Q := he ▸ Finset.mem_image.mpr ⟨C,hC,rfl⟩
      obtain ⟨D,hD,h⟩ := Finset.mem_image.mp hm
      have := himage D C (hQ.1 D hD).2 (hP.1 C hC).2 h
      rwa [this] at hD
    · intro hC
      have hm : C.image a∈mapP P := he.symm ▸ Finset.mem_image.mpr ⟨C,hC,rfl⟩
      obtain ⟨D,hD,h⟩ := Finset.mem_image.mp hm
      have := himage D C (hP.1 D hD).2 (hQ.1 C hC).2 h
      rwa [this] at hD

  have hnozero (P : Finset (Finset I)) (hP : RefPattern B P) :
      ∀ C ∈ mapP P, (0 : Fin (d+1)) ∉ C := by
    intro C hC hz
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hz
    have hib := (hP.1 D hD).2 hi
    simp only [a,dif_pos hib,e,Function.Embedding.coeFn_mk] at he
    have hh := congrArg Fin.val he
    change (Fin.castLE (by simpa using hB)
      ((Fintype.equivFin B) ⟨i, hib⟩) : Fin d).val + 1 = 0 at hh
    omega
  let complete (P : Finset (Finset (Fin (d+1)))) :=
    insert (univ \ P.biUnion id) P
  have hcomplete (P : Finset (Finset (Fin (d+1))))
      (hP : RefPattern univ P) (hz : ∀ C ∈ P, (0 : Fin (d+1)) ∉ C) :
      complete P ∈ (refPatterns (univ : Finset (Fin (d+1)))).filter
        (fun P => P.biUnion id = univ) := by
    have h0 : (0 : Fin (d+1)) ∈ univ \ P.biUnion id := by
      simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_biUnion]
      rintro ⟨C,hC,h0⟩
      exact hz C hC h0
    have hdis (C : Finset (Fin (d+1))) (hC : C ∈ P) :
        Disjoint (univ \ P.biUnion id) C := by
      apply Finset.disjoint_left.mpr
      intro i hi hc
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_biUnion.mpr ⟨C,hC,hc⟩)
    apply Finset.mem_filter.mpr
    refine ⟨(mem_refPatterns _ _).mpr ?_,?_⟩
    · constructor
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC
        · exact ⟨⟨0,h0⟩,Finset.subset_univ _⟩
        · exact hP.1 C hC
      · intro C hC D hD hne
        rcases Finset.mem_insert.mp hC with rfl | hC <;>
          rcases Finset.mem_insert.mp hD with rfl | hD
        · exact False.elim (hne rfl)
        · exact hdis D hD
        · exact (hdis C hC).symm
        · exact hP.2 C hC D hD hne
    · ext i
      constructor
      · intro _
        exact Finset.mem_univ _
      · intro _
        by_cases hi : i ∈ P.biUnion id
        · obtain ⟨C,hC,hic⟩ := Finset.mem_biUnion.mp hi
          exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_insert_of_mem hC,hic⟩
        · exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_insert_self _ _,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hrecover (P : Finset (Finset (Fin (d+1))))
      (hz : ∀ C ∈ P, (0 : Fin (d+1)) ∉ C) :
      (complete P).filter (fun C => (0 : Fin (d+1)) ∉ C) = P := by
    ext C
    simp only [complete,Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hC,hzC⟩
      · exfalso
        apply hzC
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => by
          obtain ⟨D,hD,h0⟩ := Finset.mem_biUnion.mp h
          exact hz D hD h0⟩
      · exact hC
    · intro hC
      exact ⟨Or.inr hC,hz C hC⟩
  unfold bell
  apply Finset.card_le_card_of_injOn (f := fun P => complete (mapP P))
  · intro P hP
    have hp := (mem_refPatterns B P).mp hP
    exact hcomplete _ (hmap P hp) (hnozero P hp)
  · intro P hP Q hQ he
    have hp := (mem_refPatterns B P).mp hP
    have hq := (mem_refPatterns B Q).mp hQ
    apply hinj P Q hp hq
    have hh := congrArg (fun R : Finset (Finset (Fin (d+1))) =>
      R.filter (fun C => (0 : Fin (d+1)) ∉ C)) he
    rwa [hrecover _ (hnozero P hp),hrecover _ (hnozero Q hq)] at hh

end
end Nightfall.TC31
#print axioms Nightfall.TC31.refPatterns_card_bell
