import AnchoredCircuit
import FiberCount

/-! Counting after reference-pattern localization. The pattern-cover premise
must be supplied by the actual circuit decomposition; it is not a certificate
of the full fiber theorem by itself. -/
namespace Nightfall.TC31
open Finset
open Nightfall.TensorCharacterV12.FiberCount
noncomputable section
set_option maxHeartbeats 20000000
variable {I J A P : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq P]

def supportsAtMost (R : Finset I) (d : ℕ) : Finset (Finset I) :=
  (range (d+1)).biUnion (fun u => R.powersetCard u)

theorem supportsAtMost_card (R : Finset I) (d n : ℕ) (hR : R.card ≤ n) :
    (supportsAtMost R d).card ≤ ∑ u ∈ range (d+1), n.choose u := by
  classical
  unfold supportsAtMost
  calc
    _ ≤ ∑ u ∈ range (d+1), (R.powersetCard u).card := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u _
      rw [Finset.card_powersetCard]
      exact Nat.choose_le_choose u hR

theorem sharp_cover_count (f : I → J → A) (hf : Function.Injective f)
    (B : Finset I) (d : ℕ) (hB : B.card ≤ d) (hA : 1 ≤ Fintype.card A)
    (patterns : Finset P) (forced : P → Finset J)
    (F : Finset (Finset I))
    (hcover : ∀ U ∈ F, ∃ p ∈ patterns, ∃ H : Finset J,
      H.card ≤ d-1 ∧ (forced p ∪ H).card ≤ 2*d-2 ∧
      U.card ≤ d ∧ U ⊆ eligible f B (forced p ∪ H)) :
    F.card ≤ patterns.card *
      (∑ j ∈ range (min (Fintype.card J) (d-1)+1), (Fintype.card J).choose j) *
      (∑ u ∈ range (d+1), (d*(Fintype.card A)^(2*d-2)).choose u) := by
  classical
  let N := min (Fintype.card J) (d-1)
  let C := ∑ u ∈ range (d+1), (d*(Fintype.card A)^(2*d-2)).choose u
  let Hs (p : P) (j : ℕ) :=
    ((univ : Finset J).powersetCard j).filter
      (fun H => (forced p ∪ H).card ≤ 2*d-2)
  let family (p : P) (j : ℕ) :=
    (Hs p j).biUnion (fun H => supportsAtMost (eligible f B (forced p ∪ H)) d)
  let all (p : P) := (range (N+1)).biUnion (family p)
  have hsub : F ⊆ patterns.biUnion all := by
    intro U hU
    obtain ⟨p,hp,H,hH,hunion,hUcard,hUsub⟩ := hcover U hU
    have hcard : H.card ≤ N := le_min
      (by simpa using Finset.card_le_card (Finset.subset_univ H)) hH
    apply Finset.mem_biUnion.mpr
    refine ⟨p,hp,?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨H.card,Finset.mem_range.mpr (by omega),?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨H,Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ H,rfl⟩,hunion⟩,?_⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨U.card,Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨hUsub,rfl⟩⟩
  have hfamily (p : P) (j : ℕ) : (family p j).card ≤ (Fintype.card J).choose j * C := by
    unfold family
    calc
      _ ≤ ∑ H ∈ Hs p j, (supportsAtMost (eligible f B (forced p ∪ H)) d).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Hs p j, C := by
        apply Finset.sum_le_sum
        intro H hH
        have hsize := (Finset.mem_filter.mp hH).2
        apply supportsAtMost_card
        apply (eligible_card f hf B (forced p ∪ H) d hB).trans
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right (by omega) hsize
      _ = (Hs p j).card * C := by simp
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        have h := Finset.card_le_card
          (Finset.filter_subset (s := (univ : Finset J).powersetCard j)
            (fun H => (forced p ∪ H).card ≤ 2*d-2))
        simpa [Hs,Finset.card_powersetCard] using h
  have hall (p : P) : (all p).card ≤
      (∑ j ∈ range (N+1), (Fintype.card J).choose j) * C := by
    unfold all
    calc
      _ ≤ ∑ j ∈ range (N+1), (family p j).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ range (N+1), (Fintype.card J).choose j * C :=
        Finset.sum_le_sum (fun j _ => hfamily p j)
      _ = _ := by rw [Finset.sum_mul]
  calc
    F.card ≤ (patterns.biUnion all).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ patterns, (all p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ patterns,
      (∑ j ∈ range (N+1), (Fintype.card J).choose j) * C :=
      Finset.sum_le_sum (fun p _ => hall p)
    _ = _ := by simp [N,C,Nat.mul_assoc]

end
end Nightfall.TC31
#print axioms Nightfall.TC31.sharp_cover_count
