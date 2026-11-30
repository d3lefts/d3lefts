import Models

namespace Nightfall.TensorCharacterV12
open Finset
set_option maxHeartbeats 5000000
theorem frequency_delete {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (S C : Finset I) (hCS : C ⊆ S)
    (hz : (∑ i ∈ C, f i) = 0) (hc : 3 ≤ C.card) :
    (∑ i ∈ S \ C, f i) = (∑ i ∈ S, f i) ∧ (S \ C).card + 3 ≤ S.card := by
  have hs := Finset.sum_sdiff (s₁ := C) (s₂ := S) (f := f) hCS
  rw [hz, add_zero] at hs
  exact ⟨hs, by have hh := Finset.card_sdiff_add_card_eq_card hCS; omega⟩

theorem primitive_subsupport {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (S : Finset I) :
    ∃ T : Finset I, T ⊆ S ∧ Primitive f T ∧ (∑ i ∈ T, f i) = (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : Primitive f S
    · exact ⟨S, Finset.Subset.refl S, h, rfl⟩
    · unfold Primitive at h
      push_neg at h
      obtain ⟨C, hCS, hne, hz⟩ := h
      have hp : S \ C ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
        intro heq
        obtain ⟨i, hi⟩ := hne
        have hiD : i ∈ S \ C := heq.symm ▸ hCS hi
        exact (Finset.mem_sdiff.mp hiD).2 hi
      obtain ⟨T, hT, hpT, heq⟩ := ih (S \ C) hp
      have hs := Finset.sum_sdiff (s₁ := C) (s₂ := S) (f := f) hCS
      rw [hz, add_zero] at hs
      exact ⟨T, hT.trans Finset.sdiff_subset, hpT, heq.trans hs⟩

theorem selector_disjoint {I : Type*} [DecidableEq I]
    (S C U : Finset I) (hd : Disjoint U C) :
    U ⊆ S \ C ↔ U ⊆ S := by
  constructor
  · intro h a ha
    exact (Finset.mem_sdiff.mp (h ha)).1
  · intro h a ha
    exact Finset.mem_sdiff.mpr ⟨h ha, fun hc => Finset.disjoint_left.mp hd ha hc⟩

theorem color_disjoint {I K : Type*} [DecidableEq I]
    (color : I → K) (U V : Finset I) (i j : K) (hij : i ≠ j)
    (hu : ∀ a ∈ U, color a = i) (hv : ∀ a ∈ V, color a = j) :
    Disjoint U V := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact hij ((hu a ha).symm.trans (hv a hb))

end Nightfall.TensorCharacterV12
