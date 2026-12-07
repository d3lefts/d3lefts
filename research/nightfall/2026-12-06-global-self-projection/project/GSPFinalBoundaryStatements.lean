import GSPNonlinearFiber
import GSPQuantumPredictiveSpan
import GSPInterfaceInformation
import GSPFixedCoordinate
import GSPNestedSeed
import GSPIsolationPaths
import GSPNonlinearFull
import GSPExampleEdges

noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace Nightfall.GSP.NonlinearFiber
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation Nightfall.GSP.Relabel Nightfall.GSP.Arms Nightfall.GSP.Fano
def Frozen_compressed_zero_fiber : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Zero V] [Nontrivial V],
    sliceMass (labels (tagLocal (V:=V))) (conditionalMass output (source V) 0)=
      law (s V/(1+s V)) ((1-s V)/(1+s V)) (s V/(1+s V))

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
open Matrix
def Frozen_actual_word_expectation : Prop :=
  ∀ {A O H : Type} [Fintype H] [DecidableEq H] (K : Instrument A O H),
    ∀ w ρ,wordTrace K w ρ=(ρ*effect K w).trace

def Frozen_quantum_predictive_span_iff : Prop :=
  ∀ {A O H : Type} [Fintype H] [DecidableEq H] (K : Instrument A O H) (ρ σ : Operator H),
    (∀ w,wordTrace K w ρ=wordTrace K w σ) ↔
    ∀ E∈predictiveOperatorSpan K,(ρ*E).trace=(σ*E).trace

def Frozen_effects_positive : Prop :=
  ∀ {A O H : Type} [Fintype H] [DecidableEq H] (K : Instrument A O H) (hK : ∀ a,IsKrausCP (K a)),
    ∀ w,(effect K w).PosSemidef

end Nightfall.GSP.QuantumPredictive

namespace Nightfall.GSP.Activation
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation Nightfall.GSP.Fano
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

end Nightfall.GSP.Activation

namespace Nightfall.GSP.FixedCoordinate
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.Relabel Nightfall.GSP.Fano
def Frozen_wyner_fixed_eq : Prop :=
  ∀ {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U] {X : I→Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] (u : U) (p : Plant X→ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1),
    wyner (fixedLaw u p)=wyner p

end Nightfall.GSP.FixedCoordinate

namespace Nightfall.GSP.Information
open Nightfall.GEv6
def Frozen_nested_interface_entropy : Prop :=
  ∀ {T : Type} [Fintype T] {Z : ℕ→Type}
    [∀ j,Fintype (Z j)] [∀ j,DecidableEq (Z j)]
    (z : ∀ j,T→Z j) (f : ∀ j,Z (j+1)→Z j)
    (h : ∀ j,z j=f j∘z (j+1)) (p : T→ℝ) (hp : ∀ x,0≤p x)
    (m : ℕ),
    labelConditionalEntropy (z 0) (z m) p=
      ∑ j∈Finset.range m,labelConditionalEntropy (z j) (z (j+1)) p

end Nightfall.GSP.Information

namespace Nightfall.GSP.Activation
open MeasureTheory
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

namespace Nightfall.GSP.Predictive
open Nightfall.GSP.Linear
def Frozen_bounded_paths_complete : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) [∀ i,FiniteDimensional K (X i)],
    ∀ i,boundedPaths C M (∑ j,Module.finrank K (X j)) i=leastRows C M i

def Frozen_path_word_length : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) {i : I} (p : CouplingPath C M i),
    (pathWord p).length=2*pathLength p

def Frozen_path_executable : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) {i : I} (p : CouplingPath C M i),
    ∃ (l : I) (g : X l→ₗ[K] K),g∈C l ∧
      (g.comp (readBlock l)).comp (wordLinear (isolatedModes M) (pathWord p))=
      (pathRow p).comp (readBlock i)

end Nightfall.GSP.Predictive

namespace Nightfall.GSP.NonlinearFull
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation Nightfall.GSP.Fano Nightfall.GSP.FixedCoordinate Filter Topology
def Frozen_nonlinear_full_73 : Prop :=
  ∀ (n : ℕ) (hn : 1≤n),
    let V := Fin n→ZMod 2
    let s := ((2:ℝ)⁻¹)^n
    conditionalWyner (fun x : Plant (FullBlocks V)=>Examples.nonlinearLabel (pack x))
      (uniform (Plant (FullBlocks V)))/Real.log 2=binaryEntropy s/(2*Real.log 2) ∧
    ((∑ y,sliceMass (fun x : Plant (FullBlocks V)=>Examples.nonlinearLabel (pack x))
        (uniform (Plant (FullBlocks V))) y *
      entropy (conditionalMass (fun x : Plant (FullBlocks V)=>Examples.nonlinearLabel (pack x))
        (uniform (Plant (FullBlocks V))) y))/Real.log 2) =
      (n:ℝ)/2+((1+s)/2)*(binaryEntropy (s/(1+s))/Real.log 2)

def Frozen_nonlinear_entropy_limits : Prop :=
  Tendsto (fun n : ℕ=>binaryEntropy (((2:ℝ)⁻¹)^n)/(2*Real.log 2)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ=>
      ((1+((2:ℝ)⁻¹)^n)/2)*
        (binaryEntropy ((((2:ℝ)⁻¹)^n)/(1+((2:ℝ)⁻¹)^n))/Real.log 2) -
      binaryEntropy (((2:ℝ)⁻¹)^n)/(2*Real.log 2)) atTop (𝓝 0)

end Nightfall.GSP.NonlinearFull

namespace Nightfall.GSP.Examples

def Frozen_star_exact_edge_width : Prop :=
  ∀ {J V : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] [Fintype V] (e : Bool×J) {W L : Type} [Fintype W]
    (send : V→W) (recv : W→L) (encode : V→L) (hi : Function.Injective encode)
    (h : ∀ v,recv (send v)=encode (starEdgeTarget e v)),
    Fintype.card V≤Fintype.card W

def Frozen_cancellation_exact_edge_width : Prop :=
  ∀ {J V : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] [Fintype V] (e : CancelEdge J) {W L : Type} [Fintype W]
    (send : V→W) (recv : W→L) (encode : V→L) (hi : Function.Injective encode)
    (h : ∀ v,recv (send v)=encode (cancelEdgeTarget e v)),
    Fintype.card V≤Fintype.card W

end Nightfall.GSP.Examples

namespace Nightfall.GSP.Examples

def Frozen_star_edge_attainment : Prop :=
  ∀ {J V : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] (e : Bool×J),
    ∃ send recv : V→V, ∀ v,recv (send v)=starEdgeTarget e v

def Frozen_cancellation_edge_attainment : Prop :=
  ∀ {J V : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] (e : CancelEdge J),
    ∃ send recv : V→V, ∀ v,recv (send v)=cancelEdgeTarget e v

end Nightfall.GSP.Examples

end
