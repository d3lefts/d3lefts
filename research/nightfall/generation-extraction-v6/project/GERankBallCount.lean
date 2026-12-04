import Mathlib

/-! Proposition 9.2, general characteristic-two finite generator sets.
A repeated generator cancels exactly. The resulting radius-t ball is
the image of subsets of size at most t, giving the stated binomial sum.
The separate inherited rank-two collision classification is not assumed. -/
namespace Nightfall.GEv6.RankBallCount
open Finset
open Classical
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def smallSubsets (R : Finset G) (t : ℕ) : Finset (Finset G) :=
  R.powerset.filter (fun s => s.card ≤ t)

def distinctBall (R : Finset G) (t : ℕ) : Finset G :=
  (smallSubsets R t).image (fun s => ∑ g ∈ s, g)

def repeatedBall (R : Finset G) (t : ℕ) : Set G :=
  {x | ∃ l : List G, l.length ≤ t ∧ (∀ g ∈ l, g ∈ R) ∧ l.sum = x}

/-- A generator occurring twice disappears; a generator occurring once
is inserted. This operation preserves the sum modulo characteristic two. -/
theorem toggle_sum (h₂ : ∀ g : G, g+g=0) (s : Finset G) (g : G) :
    ∃ u : Finset G, u ⊆ insert g s ∧ u.card ≤ s.card+1 ∧
      (∑ a ∈ u,a) = g + ∑ a ∈ s,a := by
  by_cases hg : g ∈ s
  · refine ⟨s.erase g,?_,?_,?_⟩
    · exact (erase_subset g s).trans (subset_insert g s)
    · exact (Nat.le_succ_of_le (card_le_card (erase_subset g s)))
    · have he := Finset.sum_erase_add s (fun a : G => a) hg
      calc
        (∑ a ∈ s.erase g,a) = (∑ a ∈ s.erase g,a) + g + g := by
          rw [add_assoc,h₂,add_zero]
        _ = (∑ a ∈ s,a) + g := by rw [he]
        _ = _ := add_comm _ _
  · refine ⟨insert g s,Subset.rfl,?_,?_⟩
    · rw [card_insert_of_notMem hg]
    · rw [sum_insert hg]

/-- Arbitrary repeated lists admit a distinct subset representation
with no increase in length. -/
theorem list_reduce (h₂ : ∀ g : G, g+g=0) (R : Finset G) (l : List G)
    (hR : ∀ g ∈ l, g ∈ R) :
    ∃ s : Finset G, s ⊆ R ∧ s.card ≤ l.length ∧ (∑ g ∈ s,g) = l.sum := by
  induction l with
  | nil => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | cons g l ih =>
    have hg : g ∈ R := hR g (by simp)
    obtain ⟨s,hs,hcard,hsum⟩ := ih (fun a ha => hR a (by simp [ha]))
    obtain ⟨u,hu,huc,hus⟩ := toggle_sum h₂ s g
    refine ⟨u,hu.trans (insert_subset hg hs),?_,?_⟩
    · simp only [List.length_cons]
      omega
    · rw [hus,hsum,List.sum_cons]

/-- Conversely a distinct subset has a repeated-list representation
of exactly its cardinality. -/
theorem subset_to_list (s : Finset G) :
    ∃ l : List G, l.length = s.card ∧ (∀ g ∈ l, g ∈ s) ∧ l.sum = ∑ g ∈ s,g := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp,by simp⟩
  | @insert g s hg ih =>
    obtain ⟨l,hl,hmem,hsum⟩ := ih
    refine ⟨g::l,?_,?_,?_⟩
    · rw [List.length_cons,hl,card_insert_of_notMem hg]
    · intro a ha
      rcases List.mem_cons.mp ha with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (hmem a h))
    · rw [List.sum_cons,hsum,Finset.sum_insert hg]

theorem repeatedBall_eq_distinct (h₂ : ∀ g : G, g+g=0) (R : Finset G) (t : ℕ) :
    repeatedBall R t = (↑(distinctBall R t) : Set G) := by
  ext x
  constructor
  · rintro ⟨l,hl,hR,rfl⟩
    obtain ⟨s,hs,hcard,hsum⟩ := list_reduce h₂ R l hR
    exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hs,hcard.trans hl⟩,hsum⟩
  · intro hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hsub,hcard⟩ := Finset.mem_filter.mp hs
    obtain ⟨l,hl,hmem,hsum⟩ := subset_to_list s
    exact ⟨l,hl.le.trans hcard,fun g hg => Finset.mem_powerset.mp hsub (hmem g hg),hsum⟩

theorem smallSubsets_card_le (R : Finset G) (t : ℕ) :
    (smallSubsets R t).card ≤ ∑ j ∈ range (t+1), R.card.choose j := by
  let S := smallSubsets R t
  have himage : S.image Finset.card ⊆ range (t+1) := by
    intro j hj
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2)
  have hfib : ∀ j ∈ S.image Finset.card,
      (S.filter (fun s => s.card=j)).card = R.card.choose j := by
    intro j hj
    have hjle : j ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp (himage hj))
    have he : S.filter (fun s => s.card=j) = R.powersetCard j := by
      ext s
      simp only [S,smallSubsets,Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hs,_⟩,hc⟩
        exact ⟨hs,hc⟩
      · rintro ⟨hs,hc⟩
        exact ⟨⟨hs,hc.le.trans hjle⟩,hc⟩
    rw [he,Finset.card_powersetCard]
  calc
    S.card = ∑ j ∈ S.image Finset.card, (S.filter (fun s => s.card=j)).card :=
      Finset.card_eq_sum_card_image Finset.card S
    _ = ∑ j ∈ S.image Finset.card, R.card.choose j := Finset.sum_congr rfl hfib
    _ ≤ ∑ j ∈ range (t+1), R.card.choose j :=
      Finset.sum_le_sum_of_subset_of_nonneg himage (fun _ _ _ => Nat.zero_le _)

/-- Exact finite upper bound of Proposition 9.2, valid even for t>|R|. -/
theorem distinctBall_card_le (R : Finset G) (t : ℕ) :
    (distinctBall R t).card ≤ ∑ j ∈ range (t+1), R.card.choose j :=
  (Finset.card_image_le).trans (smallSubsets_card_le R t)

theorem repeatedBall_card_le (h₂ : ∀ g : G, g+g=0) (R : Finset G) (t : ℕ) :
    Nat.card (repeatedBall R t) ≤ ∑ j ∈ range (t+1), R.card.choose j := by
  rw [repeatedBall_eq_distinct h₂ R t]
  change Nat.card ↥(distinctBall R t) ≤ _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact distinctBall_card_le R t

end
end Nightfall.GEv6.RankBallCount
