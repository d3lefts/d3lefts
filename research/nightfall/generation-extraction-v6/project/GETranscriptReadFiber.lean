import GETerminalTranscript

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {X : Type*} {I A : Type} [Fintype X] [Fintype A]
  [DecidableEq A] [DecidableEq I]

/-- Prefixing the root answer into a literal terminal transcript. -/
def readTranscriptJoin (i : I) (next : A → ReadTree I A)
    (z : Σ a : A, ↥(possibleReadTranscripts (next a))) :
    ↥(possibleReadTranscripts (.read i next)) :=
  ⟨(i,z.1)::z.2.val,Finset.mem_biUnion.mpr ⟨z.1,Finset.mem_univ _,
    Finset.mem_image.mpr ⟨z.2.val,z.2.property,rfl⟩⟩⟩

def readTranscriptSplitEquiv (i : I) (next : A → ReadTree I A) :
    (Σ a : A, ↥(possibleReadTranscripts (next a))) ≃
      ↥(possibleReadTranscripts (.read i next)) := by
  apply Equiv.ofBijective (readTranscriptJoin i next)
  constructor
  · rintro ⟨a,u⟩ ⟨b,v⟩ h
    have h' : (i,a)::u.val = (i,b)::v.val := congrArg Subtype.val h
    have hab : a = b := congrArg Prod.snd (List.cons.inj h').1
    subst b
    have huv : u = v := Subtype.ext (List.cons.inj h').2
    subst v
    rfl
  · intro h
    have hh := h.property
    change h.val ∈ (univ : Finset A).biUnion
      (fun a => (possibleReadTranscripts (next a)).image (fun z => (i,a)::z)) at hh
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨z,hz,hEq⟩ := Finset.mem_image.mp ha
    exact ⟨⟨a,⟨z,hz⟩⟩,Subtype.ext hEq⟩

theorem tree_transcript_read_fiber (obs : I → X → A) (i : I)
    (next : A → ReadTree I A) (x : X) (a : A)
    (h : ↥(possibleReadTranscripts (next a))) :
    treeTranscript obs (.read i next) x = readTranscriptJoin i next ⟨a,h⟩ ↔
      obs i x = a ∧ readTranscript obs x (next a) = h.val := by
  constructor
  · intro he
    have hh : (i,obs i x)::readTranscript obs x (next (obs i x)) =
        (i,a)::h.val := congrArg Subtype.val he
    have ha : obs i x = a := congrArg Prod.snd (List.cons.inj hh).1
    exact ⟨ha,by simpa only [ha] using (List.cons.inj hh).2⟩
  · rintro ⟨ha,hv⟩
    apply Subtype.ext
    change (i,obs i x)::readTranscript obs x (next (obs i x)) = (i,a)::h.val
    rw [ha,hv]

/-- A literal terminal fiber is the conjunction of the root-answer fiber and
the child-tree transcript fiber, without source-support assumptions. -/
theorem tree_transcript_read_slice (obs : I → X → A) (i : I)
    (next : A → ReadTree I A) (q : X → ℝ) (a : A)
    (h : ↥(possibleReadTranscripts (next a))) :
    sliceMass (treeTranscript obs (.read i next)) q (readTranscriptJoin i next ⟨a,h⟩) =
      ∑ x, if obs i x = a ∧ readTranscript obs x (next a) = h.val then q x else 0 := by
  unfold sliceMass
  apply Finset.sum_congr rfl
  intro x _
  have hf := tree_transcript_read_fiber obs i next x a h
  by_cases hx : obs i x = a ∧ readTranscript obs x (next a) = h.val
  · simp only [if_pos hx,if_pos (hf.mpr hx)]
  · simp only [if_neg hx,if_neg (fun he => hx (hf.mp he))]

/-- Conditioned child transcript probabilities are exact literal joint masses
divided by the root-answer mass, including zero-mass root answers. -/
theorem tree_transcript_child_slice (obs : I → X → A) (i : I)
    (next : A → ReadTree I A) (q : X → ℝ) (a : A)
    (h : ↥(possibleReadTranscripts (next a))) :
    sliceMass (treeTranscript obs (next a)) (conditionalMass (obs i) q a) h =
      sliceMass (treeTranscript obs (.read i next)) q
        (readTranscriptJoin i next ⟨a,h⟩) / sliceMass (obs i) q a := by
  rw [tree_transcript_read_slice,Finset.sum_div]
  change (∑ x, if treeTranscript obs (next a) x = h then
    conditionalMass (obs i) q a x else 0) = _
  apply Finset.sum_congr rfl
  intro x _
  have hf : treeTranscript obs (next a) x = h ↔
      readTranscript obs x (next a) = h.val :=
    ⟨fun he => congrArg Subtype.val he,fun he => Subtype.ext he⟩
  by_cases ha : obs i x = a <;>
    by_cases hh : readTranscript obs x (next a) = h.val <;>
    simp [conditionalMass,hf,ha,hh]

end
end Nightfall.GEv6
