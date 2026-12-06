import GETerminalTranscript

namespace Nightfall.GEv6
open Finset Real
noncomputable section

section Lossless
variable {X Y T : Type*} [Fintype X] [Fintype Y] [Fintype T] [DecidableEq Y]

theorem slice_of_injective_support (c : X → Y) (q : X → ℝ)
    (hi : Set.InjOn c {x | q x ≠ 0}) (x : X) (hx : q x ≠ 0) :
    sliceMass c q (c x) = q x := by
  classical
  unfold sliceMass
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    by_cases h : c y = c x
    · have hz : q y = 0 := by
        by_contra hn
        exact hy (hi hn hx h)
      simp [hz]
    · simp [h]
  · simp

theorem entropy_of_injective_support (c : X → Y) (q : X → ℝ)
    (hi : Set.InjOn c {x | q x ≠ 0}) :
    entropy (sliceMass c q) = entropy q := by
  calc
    _ = ∑ y, sliceMass c q y * (-Real.log (sliceMass c q y)) := by
      unfold entropy
      apply Finset.sum_congr rfl
      intro y _
      simp [Real.negMulLog]
    _ = ∑ x, q x * (-Real.log (sliceMass c q (c x))) :=
      by
        let F := fun y => -Real.log (sliceMass c q y)
        change (∑ y, sliceMass c q y * F y) = ∑ x, q x * F (c x)
        unfold sliceMass
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (c x)]
        · simp
        · intro y _ hy
          rw [if_neg (fun h => hy h.symm), zero_mul]
        · simp
    _ = entropy q := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : q x = 0
      · simp [hx,Real.negMulLog]
      · rw [slice_of_injective_support c q hi x hx]
        simp [Real.negMulLog]

/-- A statistic that is injective on the chosen conditional support
preserves the finite information of every latent decomposition there. -/
theorem information_of_lossless_projection (c : X → Y)
    (w : T → ℝ) (Q : T → X → ℝ) (s : Set X)
    (hi : Set.InjOn c s) (hs : ∀ t x, Q t x ≠ 0 → x ∈ s) :
    generatorInfo w (observationRows c Q) = generatorInfo w Q := by
  have hm : ∀ x, mixture w Q x ≠ 0 → x ∈ s := by
    intro x h
    by_contra hx
    have hz (t : T) : Q t x = 0 := by
      by_contra hn
      exact hx (hs t x hn)
    exact h (by simp [mixture,hz])
  have hmap : mixture w (observationRows c Q) = sliceMass c (mixture w Q) :=
    observation_mixture c w Q
  have hh (t : T) : entropy (observationRows c Q t) = entropy (Q t) :=
    entropy_of_injective_support c (Q t) (fun _ hx _ hy e => hi (hs t _ hx) (hs t _ hy) e)
  unfold generatorInfo
  rw [hmap,entropy_of_injective_support c (mixture w Q)
    (fun _ hx _ hy e => hi (hm _ hx) (hm _ hy) e)]
  simp_rw [hh]

end Lossless

section Coordinates
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {T : Type*} [Fintype T]

theorem transcript_answer_consistent (r : ReadTree I A) (x : I → A) (j : I) (a : A)
    (h : (j,a) ∈ readTranscript (fun k z => z k) x r) : x j = a := by
  induction r with
  | stop y => simp [readTranscript] at h
  | read i next ih =>
    simp only [readTranscript,List.mem_cons] at h
    rcases h with h | h
    · cases h
      rfl
    · exact ih (x i) h

def tailOfTranscript (h : List (I × A)) (x : I → A) :
    {j : I // j ∉ h.map Prod.fst} → A := fun j => x j.val

theorem unread_projection_inj_on_history (r : ReadTree I A)
    (h : ↥(possibleReadTranscripts r)) :
    Set.InjOn (tailOfTranscript h.val) {x | treeTranscript (fun k z => z k) r x = h} := by
  intro x hx y hy eq
  have hx' : readTranscript (fun k z => z k) x r = h.val := congrArg Subtype.val hx
  have hy' : readTranscript (fun k z => z k) y r = h.val := congrArg Subtype.val hy
  funext j
  by_cases hj : j ∈ h.val.map Prod.fst
  · rcases List.mem_map.mp hj with ⟨⟨k,a⟩,ha,hk⟩
    change k = j at hk
    subst k
    exact (transcript_answer_consistent r x j a (hx'.symm ▸ ha)).trans
      (transcript_answer_consistent r y j a (hy'.symm ▸ ha)).symm
  · exact congrFun eq ⟨j,hj⟩

/-- The remaining information at a history concerns exactly its unread
coordinates, even when the sampling schedule depended on previous answers. -/
theorem posterior_unread_information (r : ReadTree I A) (w : T → ℝ)
    (Q : T → (I → A) → ℝ) (h : ↥(possibleReadTranscripts r)) :
    let c := treeTranscript (fun k z => z k) r
    generatorInfo (childWeight c w Q h) (childRow c Q h) =
      generatorInfo (childWeight c w Q h)
        (observationRows (tailOfTranscript h.val) (childRow c Q h)) := by
  classical
  dsimp only
  symm
  apply information_of_lossless_projection _ _ _
    {x | treeTranscript (fun k z => z k) r x = h} (unread_projection_inj_on_history r h)
  intro t x hx
  change treeTranscript (fun k z => z k) r x = h
  by_contra hh
  exact hx (by simp [childRow,conditionalMass,hh])

end Coordinates
end
end Nightfall.GEv6
