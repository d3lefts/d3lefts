import AnchoredCircuit

namespace Nightfall.TC21
open Finset
open Nightfall.TensorCharacterV12.Wave4
open Nightfall.TensorCharacterV12.Wave6 (Primitive)
open Nightfall.TensorCharacterV12.FiberCount
open Nightfall.StructuralInformation.TensorMinimalZeroCircuit
open Nightfall.StructuralInformation.TensorSymmetricDifferenceXor
set_option maxHeartbeats 30000000
noncomputable section

/-- A reference pattern consists of disjoint nonempty subsets of B.
Unused reference rows need no block. -/
def RefPattern {I : Type*} [DecidableEq I] (B : Finset I) (P : Finset (Finset I)) : Prop :=
  (∀ C ∈ P, C.Nonempty ∧ C ⊆ B) ∧
  (∀ C ∈ P, ∀ C' ∈ P, C ≠ C' → Disjoint C C')

def anchors {I J A : Type*} [Fintype J] [DecidableEq J] [DecidableEq I]
    (f : I → J → A) (P : Finset (Finset I)) : Finset J :=
  P.biUnion (varying f)

/-- The two locality budgets are accumulated by removing actual minimal
zero circuits, rather than assuming a reference partition certificate. -/
theorem anchored_cover_aux {I J A G : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup G] (f : I → J → A) (g : I → G)
    (hlocal : ∀ E : Finset I, IsMinimalZeroCircuit g E → (varying f E).card+2 ≤ E.card)
    (hanchor : ∀ E C : Finset I, IsMinimalZeroCircuit g E → C.Nonempty → C ⊂ E →
      (varying f E \ varying f C).card+C.card+1≤E.card)
    (U B D : Finset I) (hp : Primitive g U) (hq : Primitive g B)
    (hD : D ⊆ (U \ B) ∪ (B \ U)) (hz : (∑ i ∈ D,g i)=0) :
    ∃ P : Finset (Finset I), ∃ S : Finset J,
      RefPattern (D∩B) P ∧ anchors f P ⊆ S ∧
      (S \ anchors f P).card+(if D.Nonempty then 1 else 0)≤(D∩U).card ∧
      S.card+(if D.Nonempty then 2 else 0)≤D.card ∧
      (∀ a ∈ D∩U, ∃ b ∈ D∩B, ∀ j ∉ S,f a j=f b j) := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hne : D.Nonempty
    · obtain ⟨E,hED,hE,hrest,hpr⟩ := remove_minimal_circuit_preserves_zero g D hne hz
      let C := E∩B
      let A' := E∩U
      let R := D \ E
      have hEsub := hED.trans hD
      have hC : C.Nonempty := by
        by_contra hn
        have hs : E⊆U := by
          intro i hi
          rcases Finset.mem_union.mp (hEsub hi) with h | h
          · exact (Finset.mem_sdiff.mp h).1
          · exact False.elim (hn ⟨i,Finset.mem_inter.mpr ⟨hi,(Finset.mem_sdiff.mp h).1⟩⟩)
        exact hp E hs hE.1 hE.2.1
      have hA : A'.Nonempty := by
        by_contra hn
        have hs : E⊆B := by
          intro i hi
          rcases Finset.mem_union.mp (hEsub hi) with h | h
          · exact False.elim (hn ⟨i,Finset.mem_inter.mpr ⟨hi,(Finset.mem_sdiff.mp h).1⟩⟩)
          · exact (Finset.mem_sdiff.mp h).1
        exact hq E hs hE.1 hE.2.1
      have hCpr : C⊂E := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,?_⟩
        intro he
        exact hq E (by rw [← he]; exact Finset.inter_subset_right) hE.1 hE.2.1
      have hsplit : C.card+A'.card=E.card := by
        have hu : C∪A'=E := by
          ext i
          simp only [C,A',Finset.mem_union,Finset.mem_inter]
          constructor
          · tauto
          · intro hi
            rcases Finset.mem_union.mp (hEsub hi) with h|h
            · exact Or.inr ⟨hi,(Finset.mem_sdiff.mp h).1⟩
            · exact Or.inl ⟨hi,(Finset.mem_sdiff.mp h).1⟩
        have hd : Disjoint C A' := Finset.disjoint_left.mpr (by
          intro i hi hj
          rcases Finset.mem_union.mp (hEsub (Finset.mem_inter.mp hi).1) with h|h
          · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hi).2
          · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hj).2)
        rw [← Finset.card_union_of_disjoint hd,hu]
      obtain ⟨P,S,hP,hFS,hfree,hsize,hmatch⟩ :=
        ih R hpr (Finset.sdiff_subset.trans hD) hrest
      have hPC : C∉P := by
        intro hc
        obtain ⟨i,hi⟩ := hC
        have hiR := (Finset.mem_inter.mp ((hP.1 C hc).2 hi)).1
        exact (Finset.mem_sdiff.mp hiR).2 (Finset.mem_inter.mp hi).1
      have hP' : RefPattern (D∩B) (insert C P) := by
        constructor
        · intro F hF
          rcases Finset.mem_insert.mp hF with rfl|hF
          · exact ⟨hC,fun i hi => Finset.mem_inter.mpr
              ⟨hED (Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hi).2⟩⟩
          · refine ⟨(hP.1 F hF).1,?_⟩
            intro i hi
            have hh := Finset.mem_inter.mp ((hP.1 F hF).2 hi)
            exact Finset.mem_inter.mpr ⟨Finset.sdiff_subset hh.1,hh.2⟩
        · intro F hF G hG hne'
          have hdis (G : Finset I) (hG : G∈P) : Disjoint C G :=
            Finset.disjoint_left.mpr (by
              intro i hi hj
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp ((hP.1 G hG).2 hj)).1).2
                (Finset.mem_inter.mp hi).1)
          rcases Finset.mem_insert.mp hF with rfl|hF <;>
            rcases Finset.mem_insert.mp hG with rfl|hG
          · exact False.elim (hne' rfl)
          · exact hdis _ hG
          · exact (hdis _ hF).symm
          · exact hP.2 F hF G hG hne'
      let V := varying f E
      have hvar : varying f C⊆V := by
        intro j hj
        obtain ⟨a,ha,b,hb,hn⟩ := (Nightfall.TensorCharacterV21.mem_varying_iff f C j).mp hj
        exact (Nightfall.TensorCharacterV21.mem_varying_iff f E j).mpr
          ⟨a,(Finset.mem_inter.mp ha).1,b,(Finset.mem_inter.mp hb).1,hn⟩
      have hF' : anchors f (insert C P)=varying f C ∪ anchors f P := by
        simp [anchors,Finset.biUnion_insert]
      have hFsub : anchors f (insert C P) ⊆ V∪S := by
        rw [hF']
        exact Finset.union_subset (hvar.trans Finset.subset_union_left)
          (hFS.trans Finset.subset_union_right)
      have hfsub : (V∪S) \ anchors f (insert C P) ⊆
          (V \ varying f C) ∪ (S \ anchors f P) := by
        rw [hF']
        intro j hj
        obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
        rcases Finset.mem_union.mp hj with h|h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
            ⟨h,fun hh => hn (Finset.mem_union.mpr (Or.inl hh))⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr
            ⟨h,fun hh => hn (Finset.mem_union.mpr (Or.inr hh))⟩))
      have hfree' := hanchor E C hE hC hCpr
      have hloc := hlocal E hE
      change (V \ varying f C).card+C.card+1≤E.card at hfree'
      change V.card+2≤E.card at hloc
      have hcount := Finset.card_le_card hfsub
      have hcount' := Finset.card_union_le (V \ varying f C) (S \ anchors f P)
      have hVScard := Finset.card_union_le V S
      have hRcard : R.card+E.card=D.card := by
        change (D \ E).card+E.card=D.card
        rw [Finset.card_sdiff_of_subset hED]
        exact Nat.sub_add_cancel (Finset.card_le_card hED)
      have hRUcard : (R∩U).card+A'.card=(D∩U).card := by
        have he : (D∩U) \ A'=R∩U := by
          ext i
          simp only [R,A',Finset.mem_sdiff,Finset.mem_inter]
          tauto
        have hsub : A'⊆D∩U := Finset.inter_subset_inter hED (Finset.Subset.refl U)
        rw [← he,Finset.card_sdiff_of_subset hsub]
        have hh := Finset.card_le_card hsub
        omega
      refine ⟨insert C P,V∪S,hP',hFsub,?_,?_,?_⟩
      · rw [if_pos hne]
        split_ifs at hfree <;> omega
      · rw [if_pos hne]
        split_ifs at hsize <;> omega
      · intro a ha
        obtain ⟨haD,haU⟩ := Finset.mem_inter.mp ha
        by_cases haE : a∈E
        · obtain ⟨b,hb⟩ := hC
          have hbE := (Finset.mem_inter.mp hb).1
          refine ⟨b,Finset.mem_inter.mpr ⟨hED hbE,(Finset.mem_inter.mp hb).2⟩,?_⟩
          intro j hj
          by_contra hn
          apply hj
          exact Finset.mem_union.mpr (Or.inl ((Nightfall.TensorCharacterV21.mem_varying_iff f E j).mpr
            ⟨a,haE,b,hbE,hn⟩))
        · obtain ⟨b,hb,h⟩ := hmatch a (Finset.mem_inter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨haD,haE⟩,haU⟩)
          refine ⟨b,Finset.mem_inter.mpr ⟨Finset.sdiff_subset
            (Finset.mem_inter.mp hb).1,(Finset.mem_inter.mp hb).2⟩,?_⟩
          intro j hj
          exact h j (fun hh => hj (Finset.mem_union.mpr (Or.inr hh)))
    · have he : D=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst D
      exact ⟨∅,∅,by simp [RefPattern],by simp [anchors],by simp [anchors],
        by simp,by simp⟩

end
end Nightfall.TC21
