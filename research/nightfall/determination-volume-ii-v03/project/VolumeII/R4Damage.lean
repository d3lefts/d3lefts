import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
/- R4 §2, received words. The erasure set is visible, the replacement set is private. -/
namespace R4
open Finset
variable {I : Type*} [DecidableEq I]

theorem splitBudget (F : Finset I) (s t : ℕ) (hb : F.card < 1+s+2*t) :
    ∃ D L R : Finset I, D ⊆ F ∧ D.card ≤ s ∧ L.card ≤ t ∧ R.card ≤ t ∧
      F ⊆ D ∪ L ∪ R := by
  obtain ⟨D,hD,hd⟩ := exists_subset_card_eq (min_le_right s F.card)
  obtain ⟨L,hL,hl⟩ := exists_subset_card_eq (min_le_right t (F \ D).card)
  refine ⟨D,L,(F \ D) \ L,hD,by omega,by omega,?_,?_⟩
  · rw [card_sdiff_of_subset hL]
    rw [card_sdiff_of_subset hD] at hl ⊢
    omega
  · intro i hi
    by_cases d : i ∈ D
    · exact mem_union_left _ (mem_union_left _ d)
    by_cases l : i ∈ L
    · exact mem_union_left _ (mem_union_right _ l)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,d⟩,l⟩)

variable {Y : I → Type*}
abbrev LetterSet (Y : I → Type*) := (i : I) → Set (Y i)
abbrev Receipt (Y : I → Type*) := Finset I × ((i : I) → Y i)
def Accepted (U : Finset I) (s t : ℕ) (A : LetterSet Y) (r : Receipt Y) : Prop :=
  r.1 ⊆ U ∧ r.1.card ≤ s ∧ ∃ L : Finset I, L.card ≤ t ∧
    ∀ i ∈ U, i ∉ r.1 → i ∉ L → r.2 i ∈ A i
noncomputable def differences (U : Finset I) (A B : LetterSet Y) : Finset I := by
  classical
  exact U.filter (fun i => ¬ ∃ y, y ∈ A i ∧ y ∈ B i)
omit [DecidableEq I] in
@[simp] theorem diff_mem {i : I} {U : Finset I} {A B : LetterSet Y} :
    i ∈ differences U A B ↔ i ∈ U ∧ ¬ ∃ y, y ∈ A i ∧ y ∈ B i := by
  classical
  simp [differences]

theorem commonWord (U : Finset I) (s t : ℕ) (A B : LetterSet Y)
    (ha : ∀ i, (A i).Nonempty) (hb : ∀ i, (B i).Nonempty) :
    (∃ r, Accepted U s t A r ∧ Accepted U s t B r) ↔
      (differences U A B).card < 1+s+2*t := by
  classical
  constructor
  · rintro ⟨⟨D,w⟩,⟨_,hd,L,hl,al⟩,_,_,R,hr,br⟩
    have cov : differences U A B ⊆ D ∪ L ∪ R := by
      intro i hi
      obtain ⟨hu,hn⟩ := diff_mem.mp hi
      by_contra outside
      simp only [mem_union,not_or] at outside
      exact hn ⟨w i,al i hu outside.1.1 outside.1.2,br i hu outside.1.1 outside.2⟩
    have hx := card_le_card cov
    have hy := card_union_le (D ∪ L) R
    have hz := card_union_le D L
    change D.card ≤ s at hd
    omega
  · intro h
    obtain ⟨D,L,R,hD,hd,hl,hr,cov⟩ := splitBudget _ s t h
    have letters : ∀ i : I, ∃ y : Y i, (i ∈ U → i ∉ D → i ∉ L → y ∈ A i) ∧
        (i ∈ U → i ∉ D → i ∉ R → y ∈ B i) := by
      intro i
      obtain ⟨a,hA⟩ := ha i
      obtain ⟨b,hB⟩ := hb i
      by_cases l : i ∈ L
      · exact ⟨b,fun _ _ nl => (nl l).elim,fun _ _ _ => hB⟩
      by_cases r : i ∈ R
      · exact ⟨a,fun _ _ _ => hA,fun _ _ nr => (nr r).elim⟩
      by_cases u : i ∈ U ∧ i ∉ D
      · have both : ∃ y, y ∈ A i ∧ y ∈ B i := by
          by_contra hn
          have hh := cov (diff_mem.mpr ⟨u.1,hn⟩)
          simp [l,r,u.2] at hh
        obtain ⟨y,ya,yb⟩ := both
        exact ⟨y,fun _ _ _ => ya,fun _ _ _ => yb⟩
      exact ⟨a,fun _ _ _ => hA,fun hu nd _ => (u ⟨hu,nd⟩).elim⟩
    choose w hw using letters
    have du : D ⊆ U := fun _ hi => (diff_mem.mp (hD hi)).1
    exact ⟨(D,w),⟨du,hd,L,hl,fun i => (hw i).1⟩,du,hd,R,hr,fun i => (hw i).2⟩

theorem eraseDiff (U : Finset I) (q : ℕ) (A B : LetterSet Y) :
    (differences U A B).card < q ↔ ∃ D ⊆ U, D.card < q ∧ differences (U \ D) A B = ∅ := by
  constructor
  · intro h
    refine ⟨differences U A B,fun _ hi => (diff_mem.mp hi).1,h,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro i hi
    obtain ⟨hu,hn⟩ := diff_mem.mp hi
    exact (mem_sdiff.mp hu).2 (diff_mem.mpr ⟨(mem_sdiff.mp hu).1,hn⟩)
  · rintro ⟨D,_,hd,h⟩
    refine lt_of_le_of_lt (card_le_card ?_) hd
    intro i hi
    by_contra ni
    obtain ⟨hu,hn⟩ := diff_mem.mp hi
    have hh : i ∈ differences (U \ D) A B := diff_mem.mpr ⟨mem_sdiff.mpr ⟨hu,ni⟩,hn⟩
    simp [h] at hh
end R4
