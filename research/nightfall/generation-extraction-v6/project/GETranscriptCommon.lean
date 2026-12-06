import GEUnreadPosterior
import GEGK

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]

theorem full_support_cut_path (nu : (I → A) → ℝ) (C : Finset I)
    (hnu : ∀ x, 0 < nu x) (x y : PosSupport nu) :
    CutPath nu C x y := by
  let z : PosSupport nu := ⟨hybrid C x.val y.val,hnu _⟩
  apply CutPath.trans (CutPath.left x z ?_) (CutPath.right z y ?_)
  · intro i hi
    simp [z,hybrid,hi]
  · intro i hi
    have hci : i ∉ C := (Finset.mem_sdiff.mp hi).2
    simp [z,hybrid,hci]

/-- Full support makes the canonical two-sided GK label constant. -/
theorem full_support_gk_constant (nu : (I → A) → ℝ) (C : Finset I)
    (hnu : ∀ x, 0 < nu x) (k l : GKLabel nu C) : k = l := by
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective k
  obtain ⟨y,rfl⟩ := Quotient.mk_surjective l
  exact Quotient.sound (full_support_cut_path nu C hnu x y)

theorem equal_transcript_agrees_on_seen (r : ReadTree I A) (x y : I → A)
    (h : treeTranscript (fun j z => z j) r x = treeTranscript (fun j z => z j) r y)
    (j : I) (hj : j ∈ (readTranscript (fun k z => z k) x r).map Prod.fst) :
    x j = y j := by
  have h' : readTranscript (fun k z => z k) x r =
      readTranscript (fun k z => z k) y r := congrArg Subtype.val h
  rcases List.mem_map.mp hj with ⟨⟨i,a⟩,hi,he⟩
  change i = j at he
  subst i
  exact (transcript_answer_consistent r x j a hi).trans
    (transcript_answer_consistent r y j a (h' ▸ hi)).symm

/-- Any adaptive tree that reads an entire side recovers the canonical
common label from its actual answer sequence with zero error. -/
theorem common_label_decodes_after_whole_side (nu : (I → A) → ℝ) (C S : Finset I)
    (hs : S = C ∨ S = Finset.univ \ C) (x0 : PosSupport nu) (r : ReadTree I A)
    (hread : ∀ x, 0 < nu x → ∀ j ∈ S,
      j ∈ (readTranscript (fun k z => z k) x r).map Prod.fst) :
    ∃ d : ↥(possibleReadTranscripts r) → GKLabel nu C,
      ∀ x, 0 < nu x → d (treeTranscript (fun k z => z k) r x) =
        sideLabel nu C C x0 x := by
  classical
  let c := treeTranscript (fun (k : I) (z : I → A) => z k) r
  let d := fun h =>
    if hv : ∃ y : PosSupport nu, c y.val = h then
      sideLabel nu C S x0 (Classical.choose hv).val
    else sideLabel nu C S x0 x0.val
  refine ⟨d,?_⟩
  intro x hx
  change d (c x) = _
  have hv : ∃ y : PosSupport nu, c y.val = c x := ⟨⟨x,hx⟩,rfl⟩
  have he : SideAgree S (Classical.choose hv).val x := by
    intro j hj
    exact equal_transcript_agrees_on_seen r _ _ (Classical.choose_spec hv) j
      (hread _ (Classical.choose hv).property j hj)
  dsimp only [d]
  rw [dif_pos hv, sideLabel_local nu C S hs x0 _ _ he]
  exact (sideLabel_on_support nu C S hs x0 ⟨x,hx⟩).trans
    (sideLabel_on_support nu C C (Or.inl rfl) x0 ⟨x,hx⟩).symm

section Bound
variable {X T Y K : Type} [Fintype X] [Fintype T] [Fintype Y] [Fintype K]
variable [DecidableEq Y] [DecidableEq K]

/-- A common component known to the latent and recoverable from the
actual transcript contributes its entire entropy to extracted information. -/
theorem recovered_component_entropy_le (c : X → Y) (d : Y → K) (l : T → K)
    (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hQ : ∀ t x, 0 ≤ Q t x) (hQ1 : ∀ t, ∑ x, Q t x = 1)
    (hs : ∀ t x, w t * Q t x ≠ 0 → d (c x) = l t) :
    entropy (sliceMass l w) ≤ generatorInfo w (observationRows c Q) := by
  classical
  let R := observationRows c Q
  have hR (t : T) (y : Y) : 0 ≤ R t y := slice_nonneg c (Q t) (hQ t) y
  have hR1 (t : T) : ∑ y, R t y = 1 := by
    have h := Extraction.sum_sliceMass_mul c (Q t) (fun _ => (1 : ℝ))
    simpa [R,observationRows,hQ1 t] using h
  have hr (t : T) (y : Y) (hy : w t * R t y ≠ 0) : d y = l t := by
    by_contra hn
    apply hy
    unfold R observationRows sliceMass
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hxy : c x = y
    · have he : w t * Q t x = 0 := by
        by_contra hne
        exact hn (by simpa only [hxy] using hs t x hne)
      simp [hxy,he]
    · simp [hxy]
  change entropy (sliceMass l w) ≤ generatorInfo w R
  rw [fixed_generator_component_split d l w R hw hR hR1 hr]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro k _
  have hk0 := slice_nonneg l w hw k
  by_cases hk : sliceMass l w k = 0
  · simp [hk]
  · apply mul_nonneg hk0
    apply generatorInfo_nonnegative _ _ _ (conditional_total l w k hk) hR
    intro t
    unfold conditionalMass
    apply div_nonneg _ hk0
    split <;> simp [hw]
end Bound

end
end Nightfall.GEv6
