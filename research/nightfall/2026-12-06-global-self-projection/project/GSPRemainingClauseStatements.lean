import GSPIsolationWitness
import GSPInformationLedger
import GSPNonlinearFiber
import GSPQuantumPredictiveSpan
import GSPInterfaceInformation
import GSPNestedSeed

noncomputable section
open scoped BigOperators
namespace Nightfall.GSP.Isolation
open Nightfall.GSP.Linear Nightfall.GSP.Predictive
def Frozen_pathSpan_complete : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) [∀ i,FiniteDimensional K (X i)],
    ∀ i,pathSpan C M (∑ j,Module.finrank K (X j)) i=leastRows C M i

def Frozen_path_witness : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) [∀ i,FiniteDimensional K (X i)]
    (t : ℕ) (j : I) (f : X j→ₗ[K] K)
    (hf : f∈pathSet C M t j),
    ∃ (i : I) (g : X i→ₗ[K] K),g∈C i ∧
      ∃ w : List (Sum A I),w.length≤2*t ∧
        f.comp (readBlock j)=(g.comp (readBlock i)).comp (word M w)

def Frozen_strong_basis_isolation : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) [∀ i,FiniteDimensional K (X i)]
    [Fintype K] [DecidableEq K] [∀ i,Fintype (X i)]
    (j : I),
    ∃ b : Module.Basis (Fin (Module.finrank K (leastRows C M j))) K (leastRows C M j),
      ∀ k,∃ (i : I) (g : X i→ₗ[K] K),g∈C i ∧
        ∃ w : List (Sum A I),w.length≤2*(∑ l,Module.finrank K (X l)) ∧
          (b k).val.comp (readBlock j)=(g.comp (readBlock i)).comp (word M w)

end Nightfall.GSP.Isolation
namespace Nightfall.GSP.Information
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.AffineInformation
def Frozen_nested_label_ledger : Prop :=
  ∀ {S : Type} [Fintype S] {Z : ℕ→Type}
    [∀ j,Fintype (Z j)] [∀ j,DecidableEq (Z j)]
    (p : S→ℝ) (hp : ∀ s,0≤p s)
    (label : (j : ℕ)→S→Z j)
    (f : (j : ℕ)→Z (j+1)→Z j)
    (hf : ∀ j s,f j (label (j+1) s)=label j s)
    (m : ℕ),
    ledgerConditionalEntropy p (label m) (label 0)=
      ∑ j∈Finset.range m,ledgerConditionalEntropy p (label (j+1)) (label j)

def Frozen_independent_nested_labels : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {X T Z : I→Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Fintype (T i)] [∀ i,DecidableEq (T i)] [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]
    (p : (i : I)→X i→ℝ)
    (hp : ∀ i x,0≤p i x) (hp1 : ∀ i,∑ x,p i x=1)
    (t : (i : I)→X i→T i) (z : (i : I)→X i→Z i)
    (f : (i : I)→T i→Z i) (hf : ∀ i x,f i (t i x)=z i x),
    ledgerConditionalEntropy (prodMass p) (fun x : Plant X=>fun i=>t i (x i))
        (fun x : Plant X=>fun i=>z i (x i)) =
      ∑ i,ledgerConditionalEntropy (p i) (t i) (z i)

def Frozen_active_information_ledger : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) [Fintype (predictRows C M→ₗ[K] K)] [DecidableEq (predictRows C M→ₗ[K] K)] [∀ i,Fintype (localRows C M i→ₗ[K] K)] [∀ i,DecidableEq (localRows C M i→ₗ[K] K)] [∀ i,Fintype (leastRows C M i→ₗ[K] K)] [∀ i,DecidableEq (leastRows C M i→ₗ[K] K)]
    (off : A→Plant X) (p : (i : I)→X i→ℝ)
    (hp : ∀ i x,0≤p i x) (hp1 : ∀ i,∑ x,p i x=1),
    let P := prodMass p
    ledgerConditionalEntropy P (weakLabel C M) (centralLabel C M)=
      conditionalWyner (centralLabel C M) P ∧
    ledgerConditionalEntropy P (strongLabel C M) (weakLabel C M)=
      ∑ i,ledgerConditionalEntropy (p i) (rowEvalMap (leastRows C M i)) (rowEvalMap (localRows C M i)) ∧
    ledgerConditionalEntropy P (strongLabel C M) (centralLabel C M)=
      conditionalWyner (centralLabel C M) P+
        ledgerConditionalEntropy P (strongLabel C M) (weakLabel C M)

def Frozen_active_uniform_ledger : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) [Fintype (predictRows C M→ₗ[K] K)] [DecidableEq (predictRows C M→ₗ[K] K)] [∀ i,Fintype (localRows C M i→ₗ[K] K)] [∀ i,DecidableEq (localRows C M i→ₗ[K] K)] [∀ i,Fintype (leastRows C M i→ₗ[K] K)] [∀ i,DecidableEq (leastRows C M i→ₗ[K] K)]
    [Fintype K] (off : A→Plant X),
    let P := uniform (Plant X)
    let Γ := (∑ i,((Module.finrank K (leastRows C M i):ℝ)-
      Module.finrank K (localRows C M i)))*Real.log (Fintype.card K)
    ledgerConditionalEntropy P (strongLabel C M) (weakLabel C M)=Γ ∧
    ledgerConditionalEntropy P (weakLabel C M) (centralLabel C M)=conditionalWyner (centralLabel C M) P ∧
    ledgerConditionalEntropy P (strongLabel C M) (centralLabel C M)=
      conditionalWyner (centralLabel C M) P+Γ

def Frozen_nested_interface_entropy : Prop :=
  ∀ {T : Type} [Fintype T]
    {Z : ℕ→Type}
    [∀ j,Fintype (Z j)] [∀ j,DecidableEq (Z j)]
    (z : ∀ j,T→Z j) (f : ∀ j,Z (j+1)→Z j)
    (h : ∀ j,z j=f j∘z (j+1)) (p : T→ℝ) (hp : ∀ x,0≤p x)
    (m : ℕ),
    labelConditionalEntropy (z 0) (z m) p=
      ∑ j∈Finset.range m,labelConditionalEntropy (z j) (z (j+1)) p

end Nightfall.GSP.Information
namespace Nightfall.GSP.NonlinearFiber
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation Nightfall.GSP.Relabel Nightfall.GSP.Arms Nightfall.GSP.Fano
def Frozen_nonlinear_pair_wyner_73 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Zero V] [Nontrivial V],
    conditionalWyner output (source V)=binaryEntropy (s V)/2

def Frozen_nonlinear_pair_conditional_entropy_73 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Zero V] [Nontrivial V],
    (∑ u,sliceMass output (source V) u *
        entropy (conditionalMass output (source V) u)) =
      Real.log (Fintype.card V)/2 + ((1+s V)/2)*binaryEntropy (s V/(1+s V))

end Nightfall.GSP.NonlinearFiber
namespace Nightfall.GSP.QuantumPredictive
open scoped Matrix ComplexOrder MatrixOrder
open Matrix
def Frozen_quantum_predictive_span_iff : Prop :=
  ∀ {A O H : Type} [Fintype H] [DecidableEq H]
    (K : Instrument A O H) (ρ σ : Operator H),
    (∀ w,wordTrace K w ρ=wordTrace K w σ) ↔
    ∀ E∈predictiveOperatorSpan K,(ρ*E).trace=(σ*E).trace

def Frozen_effects_positive : Prop :=
  ∀ {A O H : Type} [Fintype H] [DecidableEq H]
    (K : Instrument A O H) (hK : ∀ a,IsKrausCP (K a)),
    ∀ w,(effect K w).PosSemidef

end Nightfall.GSP.QuantumPredictive
namespace Nightfall.GSP.Activation
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation Nightfall.GSP.Fano
open MeasureTheory
def Frozen_restricted_wyner_82 : Prop :=
  ∀ (n : ℕ),
    conditionalWyner (fun x=>restrictedLabel (actPack n x))
      (uniform (Plant (ActBlocks n)))=Real.log 2

def Frozen_broken_wyner_82 : Prop :=
  ∀ (n : ℕ),
    conditionalWyner (fun x=>brokenLabel (actPack n x))
      (uniform (Plant (ActBlocks n)))=Real.log 2

def Frozen_interface_information_82 : Prop :=
  ∀ (n : ℕ),
    conditionalWyner (fun x=>restrictedLabel (actPack n x))
      (uniform (Plant (ActBlocks n)))/Real.log 2=1 ∧
    conditionalWyner (fun x=>brokenLabel (actPack n x))
      (uniform (Plant (ActBlocks n)))/Real.log 2=1 ∧
    conditionalWyner (id : Plant (ActBlocks n)→Plant (ActBlocks n))
      (uniform (Plant (ActBlocks n)))=0 ∧
    n+3-3=n ∧ n+3-(n+3)=0

def Frozen_finite_table_seed_average : Prop :=
  ∀ {R : Type} [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] (τ : ℕ)
    (π : R→List F→Action)
    [MeasurableSpace (PolicyTable τ)] [MeasurableSingletonClass (PolicyTable τ)]
    (hT : Measurable (fun r=>restrictPolicy τ (π r))),
    ∃ w : PolicyTable τ→ℝ,
      (∀ t,0≤w t) ∧ (∑ t,w t=1) ∧
      (∀ g : PolicyTable τ→ℝ,
        (∫ r,g (restrictPolicy τ (π r)) ∂μ)=∑ t,w t*g t)

end Nightfall.GSP.Activation
end
