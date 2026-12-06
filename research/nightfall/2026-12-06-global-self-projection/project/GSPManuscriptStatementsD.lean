import GSPMinima
import GSPProductKernel

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GSP.Linear Nightfall.GSP.Predictive
open Nightfall.GEv6 Nightfall.GSP.Information

noncomputable section

section Edge
variable {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
variable [∀ i,FiniteDimensional K (X i)]

/-- Actual one-round, no-relay message protocol. A sender has only its
own current encoded state; a recipient sees its own state and its
incoming messages. The converse is not given a hypothetical edge
decoder for the microscopic next-state contribution. -/
def OneRound {A : Type} {Z : I → Type} (W : I → I → Type)
    (e : (i : I) → X i → Z i)
    (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X)
    (send : A → (i j : I) → Z j → W i j)
    (recv : A → (i : I) → Z i → ((j : I) → W i j) → Z i) : Prop :=
  ∀ a i x, recv a i (e i (x i)) (fun j => send a i j (e j (x j))) =
    e i (networkStep M off a x i)

/-- The actual edge-image rank and simultaneous minimal-state
realization. For a single original mode this is Corollary 3.2;
the lower bound holds separately for every admitted mode. -/
def EdgeCapacity32 : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
    [∀ i,FiniteDimensional K (X i)]
    (M : (i j : I) → X j →ₗ[K] X i) (C : DualTuple K X) (off : Plant X),
    let T := fun (_ : Unit) => M
    let b := fun (_ : Unit) => off
    let V := leastRows C T
    let D := fun i j => (rowEvalMap (V i)).comp (M i j)
    let r := fun i j => Module.finrank K (LinearMap.range (D i j))
    (∀ (Z : I → Type) (e : (i : I) → X i → Z i),
      Encodes C T b e →
      ∀ (W : I → I → Type) [∀ i j,Fintype (W i j)]
        (send : Unit → (i j : I) → Z j → W i j)
        (recv : Unit → (i : I) → Z i → ((j : I) → W i j) → Z i),
        OneRound W e T b send recv →
        ∀ i j, j≠i → Fintype.card K ^ r i j ≤ Fintype.card (W i j)) ∧
    (∀ i j,Nat.card (LinearMap.range (D i j)) = Fintype.card K ^ r i j) ∧
    (∃ send : Unit → (i j : I) → (V j →ₗ[K] K) → LinearMap.range (D i j),
      ∃ recv : Unit → (i : I) → (V i →ₗ[K] K) →
          ((j : I) → LinearMap.range (D i j)) → (V i →ₗ[K] K),
      OneRound (fun i j => LinearMap.range (D i j))
        (fun i => rowEvalMap (V i)) T b send recv ∧
      (∀ i j, r i j=0 → Nat.card (LinearMap.range (D i j))=1))

end Edge

open Nightfall.GSP.Refinement

/-- Exact product quotient, including a deterministic encoder and the
actual local next-state marginals on the original graph. -/
def StochasticMinimum61 : Prop :=
  ∀ (I A : Type) [Fintype I] [DecidableEq I] (S O : I → Type)
    [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)]
    (K : A → (i : I) → Plant S → S i → ℝ)
    (out : (i : I) → S i → O i)
    (N : I → I → Prop),
    (∀ a i x u,0 ≤ K a i x u) →
    (∀ a i x,∑ u,K a i x u=1) →
    (∀ a i x y,(∀ j,N i j → x j=y j) → K a i x=K a i y) →
    ∃ n, let R := iter (O := Unit) K out n
    let Q := fun i => Quotient (localSetoid R (iter_equivalent K out n) i)
    let e := label R (iter_equivalent K out n)
    iter (O := Unit) K out (n+1)=R ∧
    (∀ P,Refines P (recordRel out) → Stable K P → Refines P R) ∧
    ∀ [∀ i,Fintype (Q i)] [∀ i,DecidableEq (Q i)],
    (∃ rep : (i : I) → Q i → S i,
      let p := fun a i (z : Plant Q) => sliceMass (e i)
        (K a i (ProductKernel.representative rep z))
      (∀ i z,e i (rep i z)=z) ∧
      (∀ i x,out i (rep i (e i x))=out i x) ∧
      (∀ a i z u,0 ≤ p a i z u) ∧ (∀ a i z,∑ u,p a i z u=1) ∧
      (∀ a i z z',(∀ j,N i j → z j=z' j) → p a i z=p a i z') ∧
      (∀ a x,sliceMass (ProductKernel.encode e) (ProductKernel.joint K a x) =
        prodMass (fun i => p a i (ProductKernel.encode e x)))) ∧
    (∀ (Z : I → Type) [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]
      (f : (i : I) → S i → Z i),
      (∀ i,Function.Surjective (f i)) →
      (∀ i u v,f i u=f i v → out i u=out i v) →
      (∀ a x y,(∀ j,f j (x j)=f j (y j)) →
        ∀ i,sliceMass (f i) (K a i x)=sliceMass (f i) (K a i y)) →
      ∀ i,Fintype.card (Q i) ≤ Fintype.card (Z i))

end
end Nightfall.GSP.Manuscript
