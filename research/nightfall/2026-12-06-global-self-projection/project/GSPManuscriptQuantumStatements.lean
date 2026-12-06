import GSPQuantumKraus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Nightfall.GSP.Manuscript
open scoped InnerProductSpace BigOperators
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Quantum

noncomputable section

section CommonChannel
variable {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
variable {X H R P W : I → Type} {J O E Q : Type}
  [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
  [∀ i,FiniteDimensional K (X i)]
  [∀ i,NormedAddCommGroup (H i)] [∀ i,InnerProductSpace ℂ (H i)]
  [∀ i,FiniteDimensional ℂ (H i)]
  [∀ i,NormedAddCommGroup (R i)] [∀ i,InnerProductSpace ℂ (R i)]
  [∀ i,Fintype (P i)] [∀ i,Fintype (W i)]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [FiniteDimensional ℂ J]
  [NormedAddCommGroup O] [InnerProductSpace ℂ O] [FiniteDimensional ℂ O]
  [Fintype E] [Fintype Q]

/-- A single joint initialization map, represented by finite weighted
pure-state ensembles. Each bipartition is the same density operator
as the product of its local ensemble and the remaining factors.
Changing only one local input cannot change the rest factor. -/
def ProductEncoding
    (T : ∀ i,ProductPreparation (H i) (R i) J)
    (v : ∀ i,X i → P i → H i)
    (rest : ∀ i,Plant X → W i → R i)
    (prep : Plant X → Q → J) : Prop :=
  (∀ i x,∑ p,‖v i x p‖^2=1) ∧
  (∀ i x,∑ p,‖rest i x p‖^2=1) ∧
  (∀ i x y,(∀ j,j≠i → x j=y j) → rest i x=rest i y) ∧
  (∀ i x,SameDensity (prep x) (productEnsemble (T i) (v i (x i)) (rest i x)))

/-- A single common trace-preserving channel for each admitted mode,
and one common readout channel, not separate witnesses granted for
individual pairs of inputs. Pure classical output vectors are
orthogonal for distinct records. -/
def StrongCommonChannel64 {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (off : A → Plant X)
    (T : ∀ i,ProductPreparation (H i) (R i) J)
    (v : ∀ i,X i → P i → H i)
    (rest : ∀ i,Plant X → W i → R i)
    (prep : Plant X → Q → J)
    (read : KrausFamily J O E)
    (step : A → KrausFamily J J E)
    (recvec : ((i : I) → (C i →ₗ[K] K)) → O)
    [∀ i,Fintype (leastRows C M i →ₗ[K] K)] : Prop :=
  ProductEncoding T v rest prep →
  (∀ a b,a≠b → inner ℂ (recvec a) (recvec b)=0) →
  (∀ x,SameDensity (outputEnsemble read (prep x))
    (fun _ : Unit => recvec (record C x))) →
  (∀ a x,SameDensity (outputEnsemble (step a) (prep x))
    (prep (networkStep M off a x))) →
  ∀ i,Fintype.card K ^ Module.finrank K (leastRows C M i) ≤ Module.finrank ℂ (H i)

/-- A common channel for every complete chosen word reads its terminal
record. Full-history reproduction implies this condition. The channel
may be centralized, and has no other input-dependent initial memory. -/
def WeakCommonChannel65 {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (off : A → Plant X)
    (T : ∀ i,ProductPreparation (H i) (R i) J)
    (v : ∀ i,X i → P i → H i)
    (rest : ∀ i,Plant X → W i → R i)
    (prep : Plant X → Q → J)
    (read : List A → KrausFamily J O E)
    (recvec : ((i : I) → (C i →ₗ[K] K)) → O)
    [∀ i,Fintype (localRows C M i →ₗ[K] K)] : Prop :=
  ProductEncoding T v rest prep →
  (∀ a b,a≠b → inner ℂ (recvec a) (recvec b)=0) →
  (∀ w x,SameDensity (outputEnsemble (read w) (prep x))
    (fun _ : Unit => recvec (record C (run (networkStep M off) w x)))) →
  ∀ i,Fintype.card K ^ Module.finrank K (localRows C M i) ≤ Module.finrank ℂ (H i)

end CommonChannel

end
end Nightfall.GSP.Manuscript
