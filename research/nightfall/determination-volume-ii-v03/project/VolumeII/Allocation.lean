import VolumeII.Placement
/-! Chapter 7. Distinct path identities permit exact counting even when several
paths carry the same role. Chapter 8. An untested survivor supplies no receipt. -/
namespace VolumeII.Placement
open Finset
variable {I : Type} [DecidableEq I]
def kept (bank : ℕ → Finset I) (s : Finset ℕ) (D : Finset I) := (s.biUnion bank) \ D

theorem tolerates (bank : ℕ → Finset I) (dis : ∀ i j, i ≠ j → Disjoint (bank i) (bank j))
    (t g f : ℕ) :
    (∀ s ⊆ range (t+g), s.card = t → ∀ D, D.card ≤ f → (kept bank s D).Nonempty) ↔
      Holds t g f (fun j => (bank j).card) := by
  have count (s : Finset ℕ) : (s.biUnion bank).card = ∑ j ∈ s, (bank j).card :=
    card_biUnion (fun i _ j _ h => dis i j h)
  constructor
  · intro all s l e
    rw [←count]
    by_contra! small
    have k := all s l e (s.biUnion bank) (by omega)
    simp [kept] at k
  · intro h s l e D b
    have k := h s l e
    rw [←count] at k
    obtain ⟨i,m,n⟩ := exists_mem_notMem_of_card_lt_card (show D.card < (s.biUnion bank).card by omega)
    exact ⟨i,mem_sdiff.mpr ⟨m,n⟩⟩

def negative (pool asked : Finset I) (receipt : Bool) :=
  (pool \ asked).card ≤ if receipt then 0 else 1

theorem remaining (pool asked : Finset I) :
    negative pool asked false ↔
      (∀ i ∈ pool, i ∉ asked → ∀ j ∈ pool, j ∉ asked → i = j) := by
  simp only [negative,Bool.false_eq_true,ite_false,card_le_one,mem_sdiff]
  grind

theorem health (pool : Finset I) (receipt : Bool) :
    IsLeast {n | ∃ q ⊆ pool, q.card = n ∧ negative pool q receipt}
      (pool.card - (if receipt then 0 else 1)) := by
  constructor
  · obtain ⟨q,s,e⟩ := exists_subset_card_eq (s:=pool)
      (Nat.sub_le pool.card (if receipt then 0 else 1))
    refine ⟨q,s,e,?_⟩
    rw [negative,card_sdiff_of_subset s,e]
    omega
  · rintro _ ⟨q,s,rfl,h⟩
    rw [negative,card_sdiff_of_subset s] at h
    omega

omit [DecidableEq I] in
theorem inspect (pool asked : Finset I) (k : ℕ) (sub : asked ⊆ pool) :
    (∀ invalid ⊆ pool, invalid.card ≤ k → ∃ i ∈ asked, i ∉ invalid) ↔ k+1 ≤ asked.card := by
  constructor
  · intro h
    by_contra! e
    obtain ⟨_,p,n⟩ := h _ sub (by omega)
    exact n p
  · intro h invalid _ l
    exact exists_mem_notMem_of_card_lt_card (by omega)
end VolumeII.Placement
