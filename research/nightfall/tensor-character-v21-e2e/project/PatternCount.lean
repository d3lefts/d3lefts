import AnchoredCover

namespace Nightfall.TC21
open Finset
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
noncomputable section

def canonicalLabel (c : Fin 4 → Fin 5) : Prop :=
  ∀ i : Fin 4, c i = 0 ∨ ∃ j : Fin 4, c i = j.succ ∧ j ≤ i ∧ c j = j.succ

instance (c : Fin 4 → Fin 5) : Decidable (canonicalLabel c) := by
  unfold canonicalLabel
  infer_instance

/-- Bell(5) computed by the kernel on the 625 possible label functions. -/
theorem canonicalLabel_count :
    (univ.filter canonicalLabel).card = 52 := by decide

def blockLabel (P : Finset (Finset (Fin 4))) (i : Fin 4) : Fin 5 :=
  if h : ∃ C ∈ P,i∈C then
    ((Classical.choose h).min' ⟨i,(Classical.choose_spec h).2⟩).succ
  else 0

theorem blockLabel_mem (P : Finset (Finset (Fin 4)))
    (hP : RefPattern univ P) (C : Finset (Fin 4)) (hC : C∈P) (i : Fin 4) (hi : i∈C) :
    blockLabel P i=(C.min' ⟨i,hi⟩).succ := by
  classical
  have h : ∃ D ∈ P,i∈D := ⟨C,hC,hi⟩
  unfold blockLabel
  rw [dif_pos h]
  have he : Classical.choose h = C := by
    by_contra hn
    have hd := hP.2 _ (Classical.choose_spec h).1 _ hC hn
    exact Finset.disjoint_left.mp hd (Classical.choose_spec h).2 hi
  subst C
  rfl

theorem blockLabel_canonical (P : Finset (Finset (Fin 4)))
    (hP : RefPattern univ P) : canonicalLabel (blockLabel P) := by
  classical
  intro i
  by_cases h : ∃ C ∈ P,i∈C
  · obtain ⟨C,hC,hi⟩ := h
    let j := C.min' ⟨i,hi⟩
    have hj : j∈C := Finset.min'_mem _ _
    exact Or.inr ⟨j,blockLabel_mem P hP C hC i hi,
      Finset.min'_le _ _ hi,blockLabel_mem P hP C hC j hj⟩
  · exact Or.inl (by simp [blockLabel,h])

theorem blockLabel_injective (P Q : Finset (Finset (Fin 4)))
    (hP : RefPattern univ P) (hQ : RefPattern univ Q)
    (he : blockLabel P=blockLabel Q) : P=Q := by
  classical
  have hsub (P Q : Finset (Finset (Fin 4))) (hP : RefPattern univ P)
      (hQ : RefPattern univ Q) (he : blockLabel P=blockLabel Q) : P⊆Q := by
    intro C hC
    obtain ⟨i,hi⟩ := (hP.1 C hC).1
    have hlabel := blockLabel_mem P hP C hC i hi
    rw [he] at hlabel
    have h : ∃ D ∈ Q,i∈D := by
      by_contra hn
      simp [blockLabel,hn] at hlabel
      have hv := congrArg (fun x : Fin 5 => x.val) hlabel
      simp at hv
    obtain ⟨D,hD,hiD⟩ := h
    have hmins : C.min' ⟨i,hi⟩ = D.min' ⟨i,hiD⟩ := by
      rw [blockLabel_mem Q hQ D hD i hiD] at hlabel
      exact Fin.succ_injective _ hlabel.symm
    have hCD : C=D := by
      apply Finset.Subset.antisymm
      · intro j hj
        have hjlabel := blockLabel_mem P hP C hC j hj
        rw [he] at hjlabel
        have hx : ∃ F ∈ Q,j∈F := by
          by_contra hn
          simp [blockLabel,hn] at hjlabel
          have hv := congrArg (fun x : Fin 5 => x.val) hjlabel
          simp at hv
        obtain ⟨F,hF,hjF⟩ := hx
        have hm : F.min' ⟨j,hjF⟩=D.min' ⟨i,hiD⟩ := by
          rw [blockLabel_mem Q hQ F hF j hjF] at hjlabel
          exact (Fin.succ_injective _ hjlabel).trans hmins
        have hFD : F=D := by
          by_contra hn
          exact Finset.disjoint_left.mp (hQ.2 F hF D hD hn)
            (Finset.min'_mem _ _) (hm.symm ▸ Finset.min'_mem _ _)
        exact hFD ▸ hjF
      · intro j hj
        have hjlabel := blockLabel_mem Q hQ D hD j hj
        rw [← he] at hjlabel
        have hx : ∃ F ∈ P,j∈F := by
          by_contra hn
          simp [blockLabel,hn] at hjlabel
          have hv := congrArg (fun x : Fin 5 => x.val) hjlabel
          simp at hv
        obtain ⟨F,hF,hjF⟩ := hx
        have hm : F.min' ⟨j,hjF⟩=C.min' ⟨i,hi⟩ := by
          rw [blockLabel_mem P hP F hF j hjF] at hjlabel
          exact (Fin.succ_injective _ hjlabel).trans hmins.symm
        have hFC : F=C := by
          by_contra hn
          exact Finset.disjoint_left.mp (hP.2 F hF C hC hn)
            (Finset.min'_mem _ _) (hm.symm ▸ Finset.min'_mem _ _)
        exact hFC ▸ hjF
    exact hCD.symm ▸ hD
  exact Finset.Subset.antisymm (hsub P Q hP hQ he) (hsub Q P hQ hP he.symm)

def refPatterns {I : Type*} [DecidableEq I] (B : Finset I) : Finset (Finset (Finset I)) := by
  classical
  exact B.powerset.powerset.filter (fun P => RefPattern B P)

theorem mem_refPatterns {I : Type*} [DecidableEq I] (B : Finset I) (P : Finset (Finset I)) :
    P∈refPatterns B ↔ RefPattern B P := by
  classical
  unfold refPatterns
  rw [Finset.mem_filter,Finset.mem_powerset]
  constructor
  · exact And.right
  · intro h
    exact ⟨fun C hC => Finset.mem_powerset.mpr (h.1 C hC).2,h⟩

theorem refPatterns_card_le {I : Type*} [DecidableEq I] (B : Finset I) (hB : B.card≤4) :
    (refPatterns B).card≤52 := by
  classical
  let e : B ↪ Fin 4 :=
    ⟨fun i => Fin.castLE (by simpa using hB) (Fintype.equivFin B i),
      fun i j h => (Fintype.equivFin B).injective (Fin.ext (congrArg (fun x : Fin 4 => x.val) h))⟩
  let a : I → Fin 4 := fun i => if hi : i∈B then e ⟨i,hi⟩ else 0
  have ha : Set.InjOn a (↑B : Set I) := by
    intro i hi j hj h
    have hi' : i∈B := hi
    have hj' : j∈B := hj
    simp only [a,dif_pos hi',dif_pos hj'] at h
    exact congrArg Subtype.val (e.injective h)
  let mapP : Finset (Finset I) → Finset (Finset (Fin 4)) :=
    fun P => P.image (fun C => C.image a)
  have hmap (P : Finset (Finset I)) (hP : RefPattern B P) :
      RefPattern (univ : Finset (Fin 4)) (mapP P) := by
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
  rw [← canonicalLabel_count]
  apply Finset.card_le_card_of_injOn (f := fun P => blockLabel (mapP P))
  · intro P hP
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,blockLabel_canonical _ (hmap P ((mem_refPatterns B P).mp hP))⟩
  · intro P hP Q hQ h
    have hp := (mem_refPatterns B P).mp hP
    have hq := (mem_refPatterns B Q).mp hQ
    exact hinj P Q hp hq (blockLabel_injective _ _ (hmap P hp) (hmap Q hq) h)

end
end Nightfall.TC21
#print axioms Nightfall.TC21.refPatterns_card_le
