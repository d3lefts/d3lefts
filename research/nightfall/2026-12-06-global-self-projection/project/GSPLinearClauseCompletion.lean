import GSPManuscriptEndpointsD
import GSPManuscriptEndpointsB
import GSPFeedback

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GSP.Linear Nightfall.GSP.Predictive
noncomputable section
variable {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
variable [∀ i,FiniteDimensional K (X i)]
variable {A : Type} (C : DualTuple K X)
variable (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X)

abbrev WeakLabel (i : I) := localRows C M i →ₗ[K] K
abbrev StrongLabel (i : I) := leastRows C M i →ₗ[K] K

/-- The representatives in Corollary 3.6 can be genuinely linear. -/
theorem linear_eval_right_inverse {Y : Type} [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] (V : Submodule K (Y →ₗ[K] K)) :
    ∃ R : (V →ₗ[K] K) →ₗ[K] Y, (rowEvalMap V).comp R=LinearMap.id := by
  exact (rowEvalMap V).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (rowEvalMap_surjective V))

def weakEdge (R : (i : I) → WeakLabel C M i →ₗ[K] X i)
    (a : A) (i j : I) : WeakLabel C M j →ₗ[K] WeakLabel C M i :=
  (rowEvalMap (localRows C M i)).comp ((M a i j).comp (R j))

def weakAffine (R : (i : I) → WeakLabel C M i →ₗ[K] X i)
    (a : A) (z : Plant (WeakLabel C M)) : Plant (WeakLabel C M) :=
  fun i=>(∑ j,weakEdge C M R a i j (z j))+rowEvalMap (localRows C M i) (off a i)

theorem weak_affine_is_representative
    (R : (i : I) → WeakLabel C M i →ₗ[K] X i) :
    weakAffine C M off R =
      weakStep (networkStep M off) (fun i x=>rowEvalMap (localRows C M i) x)
        (fun i z=>R i z) := by
  funext a z i
  simp only [weakAffine,weakEdge,LinearMap.comp_apply,weakStep,networkStep,map_add,map_sum]

/-- Printed weak edge-width upper bound, with a single simultaneous
point-to-point message round. Message alphabets are actual image
spaces and the receiver sums their values with the affine offset.
The local-action clause states that the reduced update depends only
on the receiving row of blocks and that receiving offset. -/
def WeakEdge36 : Prop :=
  ∃ R : (i : I) → WeakLabel C M i →ₗ[K] X i,
    (∀ i z,rowEvalMap (localRows C M i) (R i z)=z) ∧
    (∀ w x,weakOut (record C) (fun i z=>R i z)
      (run (weakAffine C M off R) w (fun i=>rowEvalMap (localRows C M i) (x i))) =
      record C (run (networkStep M off) w x)) ∧
    (∀ a i j,M a i j=0 → weakEdge C M R a i j=0) ∧
    (∀ a a' i z, (∀ j,M a i j=M a' i j) → off a i=off a' i →
      weakAffine C M off R a z i=weakAffine C M off R a' z i) ∧
    (∀ a i j,Nat.card (LinearMap.range (weakEdge C M R a i j))=
      Fintype.card K ^ Module.finrank K (LinearMap.range (weakEdge C M R a i j))) ∧
    (∀ a i j,Module.finrank K (LinearMap.range (weakEdge C M R a i j))=0 →
      Nat.card (LinearMap.range (weakEdge C M R a i j))=1) ∧
    (∃ send : (a : A) → (i j : I) → WeakLabel C M j →
        LinearMap.range (weakEdge C M R a i j),
      ∃ recv : (a : A) → (i : I) →
        ((j : I) → LinearMap.range (weakEdge C M R a i j)) → WeakLabel C M i,
      ∀ a z i,recv a i (fun j=>send a i j (z j))=weakAffine C M off R a z i)

theorem weak_edge_36 : WeakEdge36 C M off := by
  classical
  choose R hR using (fun i=>linear_eval_right_inverse (K := K) (localRows C M i))
  have hr : ∀ i z,rowEvalMap (localRows C M i) (R i z)=z := by
    intro i z
    exact DFunLike.congr_fun (hR i) z
  refine ⟨R,hr,?_,?_,?_,?_,?_,?_⟩
  · rw [weak_affine_is_representative]
    exact weak_linear_realization C M off (fun i z=>R i z) hr
  · intro a i j h
    ext z f
    simp [weakEdge,h]
  · intro a a' i z hm hb
    simp only [weakAffine,weakEdge,LinearMap.comp_apply,hm,hb]
  · intro a i j
    exact finite_vector_card (K := K) (V := ↥(LinearMap.range (weakEdge C M R a i j)))
  · intro a i j h
    rw [finite_vector_card (K := K),h,pow_zero]
  · let send : (a : A) → (i j : I) → WeakLabel C M j →
        LinearMap.range (weakEdge C M R a i j) :=
        fun a i j z=>⟨weakEdge C M R a i j z,⟨z,rfl⟩⟩
    let recv : (a : A) → (i : I) →
        ((j : I) → LinearMap.range (weakEdge C M R a i j)) → WeakLabel C M i :=
        fun a i m=>(∑ j,(m j).val)+rowEvalMap (localRows C M i) (off a i)
    exact ⟨send,recv,fun a z i=>rfl⟩

/-- Local label dynamics for the strong tier, with simultaneous
record and controller preservation for every common causal rule. -/
def StrongFeedback39 : Prop :=
  ∃ next : A → Plant (StrongLabel C M) → Plant (StrongLabel C M),
  ∃ out : Plant (StrongLabel C M) → ((i : I) → (C i →ₗ[K] K)),
    (∀ a x,next a (fun i=>rowEvalMap (leastRows C M i) (x i)) =
      fun i=>rowEvalMap (leastRows C M i) (networkStep M off a x i)) ∧
    (∀ x,out (fun i=>rowEvalMap (leastRows C M i) (x i))=record C x) ∧
    (∀ a a' i z z',
      (∀ j,M a i j=M a' i j) → off a i=off a' i →
      (∀ j,M a i j≠0 → z j=z' j) → next a z i=next a' z' i) ∧
    (∀ i z z',z i=z' i → out z i=out z' i) ∧
    ∀ (G : Type) (ctrl : G → ((i : I) → (C i →ₗ[K] K)) → A×G)
      (x : Plant X) (g : G) t,
      Feedback.closedObs (networkStep M off) (record C) ctrl (x,g) t =
      Feedback.closedObs next out ctrl ((fun i=>rowEvalMap (leastRows C M i) (x i)),g) t

theorem strong_feedback_39 : StrongFeedback39 C M off := by
  classical
  let V := leastRows C M
  let e := fun i (x : X i)=>rowEvalMap (V i) x
  let R := fun i z=>Classical.choose (rowEvalMap_surjective (V i) z)
  have hr : ∀ i z,e i (R i z)=z :=
    fun i z=>Classical.choose_spec (rowEvalMap_surjective (V i) z)
  let next := weakStep (networkStep M off) e R
  let out := weakOut (record C) R
  have he := strong_linear_attainment C M off
  have hn : ∀ a x,next a (fun i=>e i (x i)) =
        fun i=>e i (networkStep M off a x i) := by
    intro a x
    funext i
    exact he.2.2 a (fun j=>R j (e j (x j))) x (fun j=>hr j _) i
  have ho : ∀ x,out (fun i=>e i (x i))=record C x := by
    intro x
    funext i
    apply LinearMap.ext
    intro f
    exact he.2.1 i f f.property _ _ (hr i _)
  refine ⟨next,out,hn,ho,?_,?_,?_⟩
  · intro a a' i z z' hm hb hz
    change e i ((∑ j,M a i j (R j (z j)))+off a i) =
      e i ((∑ j,M a' i j (R j (z' j)))+off a' i)
    rw [←hb]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    rw [←hm j]
    by_cases h : M a i j=0
    · simp [h]
    · rw [hz j h]
  · intro i z z' h
    change rowEvalMap (C i) (R i (z i))=rowEvalMap (C i) (R i (z' i))
    rw [h]
  · intro G ctrl x g t
    apply Feedback.embedded_feedback
    intro w
    induction w generalizing x with
    | nil => exact (ho x).symm
    | cons a w ih =>
      simp only [run]
      rw [hn]
      exact ih _

end
end Nightfall.GSP.Manuscript
