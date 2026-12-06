import GETranscriptReadFiber
import GETranscriptPosteriorCompose

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {X T : Type*} {I A : Type} [Fintype X] [Fintype T] [Fintype A]
  [DecidableEq A] [DecidableEq I]

theorem transcript_pair_fiber (obs : I → X → A) (i : I) (next : A → ReadTree I A)
    (x : X) (a : A) (h : ↥(possibleReadTranscripts (next a))) :
    jointRead (obs i) (treeTranscript obs (next a)) x = (a,h) ↔
      treeTranscript obs (.read i next) x = readTranscriptJoin i next ⟨a,h⟩ := by
  rw [tree_transcript_read_fiber]
  constructor
  · intro he
    exact ⟨congrArg Prod.fst he,congrArg Subtype.val (congrArg Prod.snd he)⟩
  · rintro ⟨ha,hv⟩
    exact Prod.ext ha (Subtype.ext hv)

theorem transcript_pair_slice (obs : I → X → A) (i : I) (next : A → ReadTree I A)
    (q : X → ℝ) (a : A) (h : ↥(possibleReadTranscripts (next a))) :
    sliceMass (jointRead (obs i) (treeTranscript obs (next a))) q (a,h) =
      sliceMass (treeTranscript obs (.read i next)) q (readTranscriptJoin i next ⟨a,h⟩) := by
  unfold sliceMass
  apply Finset.sum_congr rfl
  intro x _
  have he := transcript_pair_fiber obs i next x a h
  by_cases hx : treeTranscript obs (.read i next) x = readTranscriptJoin i next ⟨a,h⟩
  · simp only [if_pos hx,if_pos (he.mpr hx)]
  · simp only [if_neg hx,if_neg (fun hj => hx (he.mp hj))]

theorem transcript_pair_posterior (obs : I → X → A) (i : I) (next : A → ReadTree I A)
    (q : X → ℝ) (a : A) (h : ↥(possibleReadTranscripts (next a))) :
    conditionalMass (jointRead (obs i) (treeTranscript obs (next a))) q (a,h) =
      conditionalMass (treeTranscript obs (.read i next)) q (readTranscriptJoin i next ⟨a,h⟩) := by
  funext x
  unfold conditionalMass
  rw [transcript_pair_slice obs i next q a h]
  have he := transcript_pair_fiber obs i next x a h
  by_cases hx : treeTranscript obs (.read i next) x = readTranscriptJoin i next ⟨a,h⟩
  · simp only [if_pos hx,if_pos (he.mpr hx)]
  · simp only [if_neg hx,if_neg (fun hj => hx (he.mp hj))]

theorem terminal_source_residual_read (obs : I → X → A) (i : I) (next : A → ReadTree I A)
    (w : T → ℝ) (Q : T → X → ℝ) (hw : ∀ t, 0 ≤ w t) (hQ : ∀ t x, 0 ≤ Q t x) :
    terminalSourceResidual obs (.read i next) w Q =
      ∑ a, sliceMass (obs i) (mixture w Q) a *
        terminalSourceResidual obs (next a) (childWeight (obs i) w Q a) (childRow (obs i) Q a) := by
  classical
  let c := treeTranscript obs (.read i next)
  let f := fun h => sliceMass c (mixture w Q) h *
    generatorInfo (childWeight c w Q h) (childRow c Q h)
  change (∑ h, f h) = _
  rw [← Equiv.sum_comp (readTranscriptSplitEquiv i next) f,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  let d := treeTranscript obs (next a)
  let wa := childWeight (obs i) w Q a
  let Qa := childRow (obs i) Q a
  change (∑ h : ↥(possibleReadTranscripts (next a)), f (readTranscriptJoin i next ⟨a,h⟩)) =
    sliceMass (obs i) (mixture w Q) a * ∑ h, sliceMass d (mixture wa Qa) h *
      generatorInfo (childWeight d wa Qa h) (childRow d Qa h)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  let k := readTranscriptJoin i next ⟨a,h⟩
  have hrow : childRow d Qa h = childRow c Q k := by
    funext t
    change conditionalMass d (conditionalMass (obs i) (Q t) a) h =
      conditionalMass c (Q t) k
    rw [nested_conditional_mass_eq (obs i) d (Q t) (hQ t) a h]
    exact transcript_pair_posterior obs i next (Q t) a h
  have hweight : childWeight d wa Qa h = childWeight c w Q k := by
    change childWeight d (childWeight (obs i) w Q a) (childRow (obs i) Q a) h = _
    rw [nested_child_weight_eq (obs i) d w Q hw hQ a h]
    funext t
    change w t * sliceMass (jointRead (obs i) d) (Q t) (a,h) /
      sliceMass (jointRead (obs i) d) (mixture w Q) (a,h) =
      w t * sliceMass c (Q t) k / sliceMass c (mixture w Q) k
    rw [transcript_pair_slice obs i next (Q t) a h,transcript_pair_slice obs i next (mixture w Q) a h]
  have hm : sliceMass (obs i) (mixture w Q) a * sliceMass d (mixture wa Qa) h =
      sliceMass c (mixture w Q) k := by
    change sliceMass (obs i) (mixture w Q) a *
      sliceMass d (mixture (childWeight (obs i) w Q a) (childRow (obs i) Q a)) h = _
    rw [child_output_mixture (obs i) w Q hQ a]
    exact (by
      dsimp only [c,k]
      rw [tree_transcript_child_slice obs i next (mixture w Q) a h]
      by_cases hz : sliceMass (obs i) (mixture w Q) a = 0
      · have h0 := paired_slice_eq_zero (obs i) d (mixture w Q)
            (fun x => Finset.sum_nonneg (fun t _ => mul_nonneg (hw t) (hQ t x))) a h hz
        rw [transcript_pair_slice obs i next (mixture w Q) a h] at h0
        simp [hz,h0]
      · field_simp)
  change sliceMass c (mixture w Q) k *
      generatorInfo (childWeight c w Q k) (childRow c Q k) =
    sliceMass (obs i) (mixture w Q) a *
      (sliceMass d (mixture wa Qa) h * generatorInfo (childWeight d wa Qa h) (childRow d Qa h))
  rw [hrow,hweight,← hm]
  ring

end
end Nightfall.GEv6
