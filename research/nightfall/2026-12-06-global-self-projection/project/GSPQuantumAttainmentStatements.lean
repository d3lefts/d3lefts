import GSPManuscriptQuantumEndpoints
import GSPMinima

namespace Nightfall.GSP.Manuscript
open scoped BigOperators InnerProductSpace
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Quantum
noncomputable section

/-- The joint basis vector is literally the tensor product of the local
basis vectors in the product-index coordinate representation. -/
def ProductBasisClaim : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {Z : I → Type}
    [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] (z w : Plant Z),
    classicalBasis z w = ∏ i,classicalBasis (z i) (w i)

/-- Orthogonal label realization on the exact original dependency graph.
On initialized basis states each step and each local readout can be
implemented by classical-label Kraus channels. No entangled resource
or extra persistent input-dependent memory is used. -/
def BasisGraphDynamics {I A : Type} [Fintype I] [DecidableEq I]
    {Z O : I → Type} [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]
    [∀ i,Fintype (O i)] [∀ i,DecidableEq (O i)]
    (N : A → I → I → Prop) (next : A → Plant Z → Plant Z)
    (out : Plant Z → Plant O) : Prop :=
  (∀ a i z z',(∀ j,N a i j → z j=z' j) → next a z i=next a z' i) ∧
  (∀ i z z',z i=z' i → out z i=out z' i) ∧
  (∀ a z,SameDensity
    (outputEnsemble (classicalMapKraus (next a)) (fun _ : Unit => classicalBasis z))
    (fun _ : Unit => classicalBasis (next a z))) ∧
  (∀ i z,SameDensity
    (outputEnsemble (classicalMapKraus (fun u : Z i => out (Function.update z i u) i))
      (fun _ : Unit => classicalBasis (z i)))
    (fun _ : Unit => classicalBasis (out z i)))

section Linear
variable {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
variable [∀ i,FiniteDimensional K (X i)]
variable {A : Type} (C : DualTuple K X)
variable (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X)
variable [∀ i,Fintype (C i →ₗ[K] K)] [∀ i,DecidableEq (C i →ₗ[K] K)]

/-- Attainment for Theorem 6.4: exact evolution of the actual minimum
strong labels and exact record readout on orthogonal product memory. -/
def StrongBasisAttainment64
    [∀ i,Fintype (leastRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (leastRows C M i →ₗ[K] K)] : Prop :=
  let Z := fun i => leastRows C M i →ₗ[K] K
  let e := fun i => rowEvalMap (leastRows C M i)
  (∀ i,Module.finrank ℂ (EuclideanSpace ℂ (Z i)) =
    Fintype.card K ^ Module.finrank K (leastRows C M i)) ∧
  ∃ next : A → Plant Z → Plant Z,
  ∃ out : Plant Z → ((i : I) → (C i →ₗ[K] K)),
    BasisGraphDynamics (fun a i j => M a i j ≠ 0) next out ∧
    (∀ a x,next a (fun i=>e i (x i)) = fun i=>e i (networkStep M off a x i)) ∧
    (∀ x,out (fun i=>e i (x i)) = record C x)

/-- Attainment for Corollary 6.5, including arbitrary controlled words.
Only the terminal record, not the encoded microscopic state, is
required to agree with the original process. -/
def WeakBasisAttainment65
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)] : Prop :=
  let Z := fun i => localRows C M i →ₗ[K] K
  let e := fun i => rowEvalMap (localRows C M i)
  (∀ i,Module.finrank ℂ (EuclideanSpace ℂ (Z i)) =
    Fintype.card K ^ Module.finrank K (localRows C M i)) ∧
  ∃ next : A → Plant Z → Plant Z,
  ∃ out : Plant Z → ((i : I) → (C i →ₗ[K] K)),
    BasisGraphDynamics (fun a i j => M a i j ≠ 0) next out ∧
    ∀ w x,SameDensity
      (outputEnsemble (classicalMapKraus (fun z=>out (run next w z)))
        (fun _ : Unit => classicalBasis (fun i=>e i (x i))))
      (fun _ : Unit => classicalBasis (record C (run (networkStep M off) w x)))

end Linear
end
end Nightfall.GSP.Manuscript
