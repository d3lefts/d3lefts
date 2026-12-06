import GSPQuantumAttainmentStatements

namespace Nightfall.GSP.Manuscript
open scoped BigOperators InnerProductSpace
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Quantum
noncomputable section

theorem product_basis_claim : ProductBasisClaim := by
  classical
  intro I _ _ Z _ _ z w
  by_cases h : z=w
  · subst w
    simp [classicalBasis,PiLp.single_apply]
  · have hi : ∃ i,z i≠w i := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨i,hi⟩ := hi
    have hp : (∏ j,classicalBasis (z j) (w j))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        simp [classicalBasis,PiLp.single_apply,hi,Ne.symm hi])
    rw [hp]
    simp [classicalBasis,PiLp.single_apply,h,Ne.symm h]

section Graph
variable {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
variable {A : Type} (C : DualTuple K X)
variable (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X)
variable [∀ i,Fintype (C i →ₗ[K] K)] [∀ i,DecidableEq (C i →ₗ[K] K)]

theorem representative_basis_graph {Z : I → Type}
    [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]
    (e : (i : I) → X i → Z i) (r : (i : I) → Z i → X i) :
    BasisGraphDynamics (fun a i j => M a i j ≠ 0)
      (weakStep (networkStep M off) e r) (weakOut (record C) r) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro a i z z' h
    have hs : (∑ j,M a i j (r j (z j))) =
        ∑ j,M a i j (r j (z' j)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hz : M a i j=0
      · simp [hz]
      · rw [h j hz]
    change e i ((∑ j,M a i j (r j (z j)))+off a i) =
      e i ((∑ j,M a i j (r j (z' j)))+off a i)
    rw [hs]
  · intro i z z' h
    change rowEvalMap (C i) (r i (z i))=rowEvalMap (C i) (r i (z' i))
    rw [h]
  · intro a z
    exact classical_basis_map _ _
  · intro i z
    have h : Function.update z i (z i)=z := by
      funext j
      by_cases hj : j=i
      · subst j; simp
      · simp [Function.update_of_ne hj]
    simpa only [h] using
      (classical_basis_map (fun u : Z i => weakOut (record C) r (Function.update z i u) i) (z i))

variable [∀ i,FiniteDimensional K (X i)]

theorem strong_basis_attainment_64
    [∀ i,Fintype (leastRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (leastRows C M i →ₗ[K] K)] :
    StrongBasisAttainment64 C M off := by
  classical
  dsimp only [StrongBasisAttainment64]
  let e := fun i (x : X i) => rowEvalMap (leastRows C M i) x
  let r := fun i z => Classical.choose (rowEvalMap_surjective (leastRows C M i) z)
  have hr : ∀ i z,e i (r i z)=z :=
    fun i z => Classical.choose_spec (rowEvalMap_surjective (leastRows C M i) z)
  have he := strong_linear_attainment C M off
  refine ⟨?_,weakStep (networkStep M off) e r,weakOut (record C) r,
    representative_basis_graph C M off e r,?_,?_⟩
  · intro i
    rw [finrank_euclideanSpace,←Nat.card_eq_fintype_card]
    exact dual_card (K := K) (Y := ↥(leastRows C M i))
  · intro a x
    funext i
    exact he.2.2 a (fun j=>r j (e j (x j))) x (fun j=>hr j _) i
  · intro x
    funext i
    apply LinearMap.ext
    intro f
    exact he.2.1 i f f.property _ _ (hr i _)

theorem weak_basis_attainment_65
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)] :
    WeakBasisAttainment65 C M off := by
  classical
  dsimp only [WeakBasisAttainment65]
  let e := fun i (x : X i) => rowEvalMap (localRows C M i) x
  let r := fun i z => Classical.choose (rowEvalMap_surjective (localRows C M i) z)
  have hr : ∀ i z,e i (r i z)=z :=
    fun i z => Classical.choose_spec (rowEvalMap_surjective (localRows C M i) z)
  refine ⟨?_,weakStep (networkStep M off) e r,weakOut (record C) r,
    representative_basis_graph C M off e r,?_⟩
  · intro i
    rw [finrank_euclideanSpace,←Nat.card_eq_fintype_card]
    exact dual_card (K := K) (Y := ↥(localRows C M i))
  · intro w x
    have h := classical_basis_map
      (fun z=>weakOut (record C) r (run (weakStep (networkStep M off) e r) w z))
      (fun i=>e i (x i))
    rw [weak_linear_realization C M off r hr] at h
    exact h

end Graph
end
end Nightfall.GSP.Manuscript
