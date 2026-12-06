import GETranscriptResidualJoin
import GETranscriptDepthGain

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {X T : Type*} {I A : Type} [Fintype X] [Fintype T] [Fintype A]
  [DecidableEq A] [DecidableEq I]

/-- The only transcript at a stopped node is empty, including off-support inputs. -/
theorem stopped_transcript_mass (obs : I → X → A) (a : A) (u : X → ℝ)
    (z : ↥(possibleReadTranscripts (ReadTree.stop (I := I) a))) :
    sliceMass (treeTranscript obs (.stop a)) u z = ∑ x,u x := by
  have h (x : X) : treeTranscript obs (.stop a) x = z := by
    apply Subtype.ext
    have hz := z.property
    simp only [possibleReadTranscripts,Finset.mem_singleton] at hz
    change [] = z.val
    exact hz.symm
  unfold sliceMass
  simp only [h,if_true]

theorem stopped_transcript_information (obs : I → X → A) (a : A)
    (w : T → ℝ) (Q : T → X → ℝ)
    (hm : (∑ t,w t = 1) ∨ (∀ t,w t = 0))
    (hr : ∀ t, w t ≠ 0 → ∑ x,Q t x = 1) :
    terminalTranscriptInfo obs (.stop a) w Q = 0 := by
  classical
  rcases hm with hm | hm
  · have htot : ∑ x,mixture w Q x = 1 := by
      unfold mixture
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      calc
        _ = ∑ t,w t := by
          apply Finset.sum_congr rfl
          intro t _
          by_cases ht : w t = 0
          · simp [ht]
          · simp [hr t ht]
        _ = 1 := hm
    unfold terminalTranscriptInfo generatorInfo
    rw [observation_mixture]
    have hOut : entropy (sliceMass (treeTranscript obs (.stop a)) (mixture w Q)) = 0 := by
      unfold entropy
      simp only [stopped_transcript_mass obs a (mixture w Q),htot,Real.negMulLog_one,Finset.sum_const_zero]
    rw [hOut]
    have hrows : ∑ t,w t * entropy (observationRows (treeTranscript obs (.stop a)) Q t) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : w t = 0
      · simp [ht]
      · unfold observationRows entropy
        simp only [stopped_transcript_mass obs a (Q t),hr t ht,Real.negMulLog_one,
          Finset.sum_const_zero,mul_zero]
    rw [hrows,sub_zero]
  · simp [terminalTranscriptInfo,generatorInfo,mixture,entropy,hm]

theorem terminal_source_residual_eq_recursion (obs : I → X → A) :
    ∀ (r : ReadTree I A) (w : T → ℝ) (Q : T → X → ℝ),
      (∀ t,0 ≤ w t) → (∀ t x,0 ≤ Q t x) →
      ((∑ t,w t = 1) ∨ (∀ t,w t = 0)) →
      (∀ t,w t ≠ 0 → ∑ x,Q t x = 1) →
      terminalSourceResidual obs r w Q = residualInfo obs w Q r := by
  intro r
  induction r with
  | stop a =>
    intro w Q hw hQ hm hr
    rw [residualInfo]
    have ht := terminal_transcript_information_identity obs (.stop a) w Q hw hQ
    rw [stopped_transcript_information obs a w Q hm hr,zero_add] at ht
    exact ht.symm
  | read i next ih =>
    intro w Q hw hQ _ _
    rw [terminal_source_residual_read obs i next w Q hw hQ,residualInfo]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply ih a _ _ (child_weight_nonnegative (obs i) w Q hw hQ a)
      (child_row_nonnegative (obs i) Q hQ a)
    · by_cases h : sliceMass (obs i) (mixture w Q) a = 0
      · exact Or.inr (fun t => by simp [childWeight,h])
      · exact Or.inl (child_weight_total (obs i) w Q a h)
    · intro t ht
      apply conditional_total
      intro hz
      exact ht (by simp [childWeight,hz])

theorem exact_literal_paid_read_ledger (obs : I → X → A) (r : ReadTree I A) (n : ℕ)
    (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t,0 ≤ w t) (hw1 : ∑ t,w t = 1)
    (hQ : ∀ t x,0 ≤ Q t x) (hQ1 : ∀ t,∑ x,Q t x = 1) (hfit : Fits n r) :
    terminalTranscriptInfo obs r w Q = ∑ k ∈ range n, gainAtDepth obs k w Q r := by
  have hterminal := terminal_transcript_information_identity obs r w Q hw hQ
  have hrec := layerwise_adaptive_information_ledger obs n w Q r hw hQ hfit
  rw [terminal_source_residual_eq_recursion obs r w Q hw hQ (Or.inl hw1)
    (fun t _ => hQ1 t)] at hterminal
  linarith

end
end Nightfall.GEv6
