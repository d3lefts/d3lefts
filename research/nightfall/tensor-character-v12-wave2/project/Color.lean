import Models

namespace Nightfall.TensorCharacterV12.Wave2
open Finset
set_option maxHeartbeats 5000000
theorem colorings_mem {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (S : Finset I) (c col : I → K) :
    col ∈ colorings S c ↔ ∀ i ∈ S, col i = c i := by
  classical
  unfold colorings
  rw [Fintype.mem_piFinset]
  constructor
  · intro h i hi
    simpa [hi] using h i
  · intro h i
    by_cases hi : i ∈ S
    · simpa [hi] using h i hi
    · simp [hi]

theorem colorings_card {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (S : Finset I) (c : I → K) :
    (colorings S c).card = Fintype.card K ^ (Fintype.card I - S.card) := by
  classical
  unfold colorings
  rw [Fintype.card_piFinset]
  have h : (∏ i : I, (if i ∈ S then ({c i} : Finset K) else univ).card) =
      ∏ i ∈ (univ : Finset I).filter (fun i => i ∉ S), Fintype.card K := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [hi]
  rw [h, Finset.prod_const]
  have hf : (univ : Finset I).filter (fun i => i ∉ S) = univ \ S := by
    ext i
    simp
  rw [hf, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]

theorem disjoint_prescription {I K : Type*} [DecidableEq I] [Nonempty K]
    (U : K → Finset I) (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) :
    ∃ c : I → K, ∀ i a, a ∈ U i → c a = i := by
  classical
  let c : I → K := fun a => if h : ∃ i, a ∈ U i then Classical.choose h else Classical.choice inferInstance
  refine ⟨c, ?_⟩
  intro i a ha
  have h : ∃ j, a ∈ U j := ⟨i, ha⟩
  have hc : a ∈ U (Classical.choose h) := Classical.choose_spec h
  have he : Classical.choose h = i := by
    by_contra hn
    exact Finset.disjoint_left.mp (hd _ _ hn) hc ha
  simp [c, h, he]

theorem signed_color_sum {I K T : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (A : Finset T)
    (S : T → Finset I) (c : T → I → K) (w : T → ℝ) (v : ℕ)
    (hv : ∀ t ∈ A, (S t).card = v) :
    (∑ col : I → K, ∑ t ∈ A, if col ∈ colorings (S t) (c t) then w t else 0) =
      ((Fintype.card K : ℝ)^(Fintype.card I-v)) * ∑ t ∈ A, w t := by
  classical
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hf : (univ : Finset (I → K)).filter (fun col => col ∈ colorings (S t) (c t)) =
      colorings (S t) (c t) := by ext col; simp
  rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, colorings_card, hv t ht]
  push_cast
  rfl

end Nightfall.TensorCharacterV12.Wave2
