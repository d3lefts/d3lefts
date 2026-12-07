import GSPQuantumEdgeReplay

namespace Nightfall.GSP.Manuscript
open scoped BigOperators InnerProductSpace
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Quantum
noncomputable section

variable {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
variable [∀ i,FiniteDimensional K (X i)]
variable {A : Type} (C : DualTuple K X)
variable (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X)
variable [∀ i,Fintype (C i →ₗ[K] K)] [∀ i,DecidableEq (C i →ₗ[K] K)]

theorem strong_graph_prefix_attainment
    [∀ i,Fintype (leastRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (leastRows C M i →ₗ[K] K)] :
    let Z := fun i => leastRows C M i →ₗ[K] K
    let enc := fun (x : Plant X) i => rowEvalMap (leastRows C M i) (x i)
    (∀ i,Module.finrank ℂ (EuclideanSpace ℂ (Z i)) =
      Fintype.card K ^ Module.finrank K (leastRows C M i)) ∧
    ∃ (recv : (a : A) → (i : I) → EdgeInputs Z (fun j => M a i j ≠ 0) → Z i)
      (obs : (i : I) → Z i → (C i →ₗ[K] K)),
    ∀ (w : List A) (x : Plant X) (t : ℕ),
      let z := run (fun a z i => recv a i (edgeRestrict (fun j => M a i j ≠ 0) z))
        (w.take t) (enc x)
      let y := run (networkStep M off) (w.take t) x
      z = enc y ∧ (fun i => obs i (z i)) = record C y := by
  classical
  dsimp only
  obtain ⟨hd,next,out,h,hstep,hout⟩ := strong_basis_attainment_64 C M off
  let Z := fun i => leastRows C M i →ₗ[K] K
  let enc := fun (x : Plant X) i => rowEvalMap (leastRows C M i) (x i)
  obtain ⟨recv,obs,hn,ho⟩ := basis_edge_implementation _ next out (enc 0) h
  have heq : (fun a (z : Plant Z) i => recv a i (edgeRestrict (fun j => M a i j ≠ 0) z)) = next := by
    funext a z i
    exact hn a i z
  have hrun (w : List A) (x : Plant X) :
      run next w (enc x) = enc (run (networkStep M off) w x) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
      change run next w (next a (enc x)) = enc (run (networkStep M off) w (networkStep M off a x))
      rw [hstep a x]
      exact ih _
  refine ⟨hd,recv,obs,?_⟩
  intro w x t
  dsimp only
  rw [heq,hrun]
  refine ⟨rfl,?_⟩
  funext i
  exact (ho i _).trans (congrFun (hout _) i)

theorem weak_graph_prefix_attainment
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)] :
    let Z := fun i => localRows C M i →ₗ[K] K
    let enc := fun (x : Plant X) i => rowEvalMap (localRows C M i) (x i)
    (∀ i,Module.finrank ℂ (EuclideanSpace ℂ (Z i)) =
      Fintype.card K ^ Module.finrank K (localRows C M i)) ∧
    ∃ (recv : (a : A) → (i : I) → EdgeInputs Z (fun j => M a i j ≠ 0) → Z i)
      (obs : (i : I) → Z i → (C i →ₗ[K] K)),
    ∀ (w : List A) (x : Plant X) (t : ℕ),
      let z := run (fun a z i => recv a i (edgeRestrict (fun j => M a i j ≠ 0) z))
        (w.take t) (enc x)
      (fun i => obs i (z i)) = record C (run (networkStep M off) (w.take t) x) := by
  classical
  dsimp only
  let Z := fun i => localRows C M i →ₗ[K] K
  let e := fun i (x : X i) => rowEvalMap (localRows C M i) x
  let enc := fun (x : Plant X) i => e i (x i)
  let r := fun i z => Classical.choose (rowEvalMap_surjective (localRows C M i) z)
  have hr : ∀ i z,e i (r i z)=z :=
    fun i z => Classical.choose_spec (rowEvalMap_surjective (localRows C M i) z)
  let next := weakStep (networkStep M off) e r
  let out := weakOut (record C) r
  obtain ⟨recv,obs,hn,ho⟩ :=
    basis_edge_implementation _ next out (enc 0) (representative_basis_graph C M off e r)
  have heq : (fun a (z : Plant Z) i => recv a i (edgeRestrict (fun j => M a i j ≠ 0) z)) = next := by
    funext a z i
    exact hn a i z
  refine ⟨(weak_basis_attainment_65 C M off).1,recv,obs,?_⟩
  intro w x t
  dsimp only
  rw [heq]
  funext i
  exact (ho i _).trans (congrFun (weak_linear_realization C M off r hr (w.take t) x) i)

end
end Nightfall.GSP.Manuscript
