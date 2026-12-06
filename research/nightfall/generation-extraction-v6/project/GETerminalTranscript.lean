import GEExtraction

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {X T : Type*} {I A : Type} [Fintype X] [Fintype T] [Fintype A]
variable [DecidableEq A] [DecidableEq I]

/-- The literal sequence of (coordinate, answer) pairs. -/
def readTranscript (obs : I → X → A) (x : X) : ReadTree I A → List (I × A)
  | .stop _ => []
  | .read i next => (i,obs i x) :: readTranscript obs x (next (obs i x))

/-- The tree, not source support, bounds the finite transcript alphabet. -/
def possibleReadTranscripts : ReadTree I A → Finset (List (I × A))
  | .stop _ => {[]}
  | .read i next =>
      (univ : Finset A).biUnion fun a =>
        (possibleReadTranscripts (next a)).image (fun z => (i,a)::z)

theorem read_transcript_mem (obs : I → X → A) (x : X) (r : ReadTree I A) :
    readTranscript obs x r ∈ possibleReadTranscripts r := by
  induction r with
  | stop y => simp [readTranscript,possibleReadTranscripts]
  | read i next ih =>
    exact Finset.mem_biUnion.mpr ⟨obs i x,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨readTranscript obs x (next (obs i x)),ih _,rfl⟩⟩

def treeTranscript (obs : I → X → A) (r : ReadTree I A) (x : X) :
    ↥(possibleReadTranscripts r) :=
  ⟨readTranscript obs x r, read_transcript_mem obs x r⟩

/-- Information in the actual labeled terminal transcript. -/
def terminalTranscriptInfo (obs : I → X → A) (r : ReadTree I A)
    (w : T → ℝ) (Q : T → X → ℝ) : ℝ :=
  generatorInfo w (observationRows (treeTranscript obs r) Q)

/-- The residual source information averaged over actual transcripts. -/
def terminalSourceResidual (obs : I → X → A) (r : ReadTree I A)
    (w : T → ℝ) (Q : T → X → ℝ) : ℝ :=
  let c := treeTranscript obs r
  ∑ h, sliceMass c (mixture w Q) h *
    generatorInfo (childWeight c w Q h) (childRow c Q h)

theorem terminal_transcript_information_identity (obs : I → X → A) (r : ReadTree I A)
    (w : T → ℝ) (Q : T → X → ℝ) (hw : ∀ t, 0 ≤ w t) (hQ : ∀ t x, 0 ≤ Q t x) :
    generatorInfo w Q = terminalTranscriptInfo obs r w Q + terminalSourceResidual obs r w Q :=
  finite_observation_info_chain (treeTranscript obs r) w Q hw hQ

theorem next_read_nonnegative_drift (obs : I → X → A) (i : I)
    (w : T → ℝ) (Q : T → X → ℝ) (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t,w t = 1)
    (hQ : ∀ t x, 0 ≤ Q t x) :
    let c := obs i
    generatorInfo w Q -
      (∑ a, sliceMass c (mixture w Q) a * generatorInfo (childWeight c w Q a) (childRow c Q a)) =
      generatorInfo w (observationRows c Q) ∧
    0 ≤ generatorInfo w (observationRows c Q) := by
  refine ⟨?_,generatorInfo_nonnegative w (observationRows (obs i) Q) hw hw1 ?_⟩
  · have h := finite_observation_info_chain (obs i) w Q hw hQ
    linarith
  · exact fun t a => slice_nonneg (obs i) (Q t) (hQ t) a

end
section FiniteExtraction
variable {X T I A : Type} [Fintype X] [Fintype T] [Fintype A] [DecidableEq A] [DecidableEq I]

/-- The manuscript extraction requirement with the observed history, not
an assumed statistical summary or an abstract bound on the number of leaves. -/
theorem adaptive_transcript_extraction_requirement (obs : I → X → A) (r : ReadTree I A)
    (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) (hQ : ∀ t x, 0 ≤ Q t x)
    (hQ1 : ∀ t, ∑ x, Q t x = 1)
    (u : T → ℝ) (hu0 : ∀ t, 0 ≤ u t) (hu1 : ∀ t, u t ≤ 1)
    (estimate : List (I × A) → ℝ) :
    (∑ t, w t * u t ^ 2 - (∑ t, w t * u t) ^ 2) -
        terminalTranscriptInfo obs r w Q / 2 ≤
      ∑ t, ∑ x, w t * Q t x * (u t - estimate (readTranscript obs x r)) ^ 2 :=
  Extraction.extraction_requirement (treeTranscript obs r) w Q hw hw1 hQ hQ1 u hu0 hu1
    (fun t => estimate t.val)

end FiniteExtraction
end Nightfall.GEv6
