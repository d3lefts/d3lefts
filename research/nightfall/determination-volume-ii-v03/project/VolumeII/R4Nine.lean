import VolumeII.GSPNine
/- §1, the nine-label procurement problem. Index 0 denotes label 9.
   These are the 78 requirements, independent of the separate Fall.Nine example. -/
namespace R4.Nine
open Finset GSP.Schedules GSP.Nine

def optimum (q n : ℕ) := (∃ U : Menu, covers row q U ∧ U.card = n) ∧
    ∀ U : Menu, covers row q U → n ≤ U.card

theorem one : optimum 1 4 :=
  ⟨⟨{1,2,3,4},(test 1 (by decide) _).mpr (by decide),by decide⟩,
    fun _ h => ((test 1 (by decide) _).mp h).1⟩

theorem five : optimum 5 8 :=
  ⟨⟨A ∪ B,(test 5 (by decide) _).mpr (by decide),by decide⟩,
    fun _ h => ((test 5 (by decide) _).mp h).1⟩

theorem forced (U : Menu) : covers row 5 U ↔ A ∪ B ⊆ U := by
  constructor
  · intro h
    have ha := eq_of_subset_of_card_le (inter_subset_left (s₁:=A) (s₂:=U))
      ((show A.card = 5 by decide).le.trans (h A (.inl rfl)))
    have hb := eq_of_subset_of_card_le (inter_subset_left (s₁:=B) (s₂:=U))
      ((show B.card = 5 by decide).le.trans (h B (.inr (.inl rfl))))
    exact union_subset (by rw [←ha];exact inter_subset_right) (by rw [←hb];exact inter_subset_right)
  intro sub E e
  have h : covers row 5 (A ∪ B) := (test 5 (by decide) _).mpr (by decide)
  exact (h E e).trans (card_le_card (inter_subset_inter Subset.rfl sub))

/-- The mixed minimum-price proof from the opening example. -/
def C : Menu := univ \ ({1,3,4} : Menu)
def mixed (U : Menu) := 5 ≤ (A ∩ U).card ∧ 5 ≤ (C ∩ U).card
theorem mixedPrice (U : Menu) (h : mixed U) : 8 ≤ U.card := by
  have k := card_union_add_card_inter (A ∩ U) (C ∩ U)
  have le : ((A ∩ U) ∪ (C ∩ U)).card ≤ U.card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  have ub : ((A ∩ U) ∩ (C ∩ U)).card ≤ 2 :=
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans
      (show (A ∩ C).card ≤ 2 by decide)
  obtain ⟨a,c⟩ := h
  omega
theorem misses :
    row C ∧ mixed (univ.erase 8) ∧ ¬covers row 5 (univ.erase 8) := by
  refine ⟨Or.inr (Or.inr ⟨{1,3,4},by decide,by decide,by decide,rfl⟩),?_,?_⟩
  · unfold mixed; decide
  rw [forced]
  decide
end R4.Nine
