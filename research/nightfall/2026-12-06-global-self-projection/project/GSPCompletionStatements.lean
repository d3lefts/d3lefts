import GSPControlledAccess
import GSPFiniteWitness
import GSPAccessUnits
import GSPFinitePolicy
import GSPRecurrentInformation
import GSPRecurrentPeriod

open scoped BigOperators Matrix ComplexOrder MatrixOrder
noncomputable section

namespace Nightfall.GSP.Predictive
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.AffineInformation Nightfall.GSP.Information Nightfall.GSP.Fano Nightfall.GSP.QuantumRAC Nightfall.GSP.Noisy

def Frozen_controlled_classical_local : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)] [∀ i,Fintype (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) (off : A→Plant X) (D : Designated C M) (i : I)
    {S L : Type} [Fintype S] [Fintype L] [DecidableEq L]
    (weight : S→ℝ) (hw : ∀ s,0≤weight s) (hw1 : ∑ s,weight s=1)
    (context : S→Plant X)
    (enc : S→X i→L→ℝ)
    (he : ∀ s x l,0≤enc s x l) (he1 : ∀ s x,∑ l,enc s x l=1)
    (guess : S→Fin (Module.finrank K (predictRows C M))→L→K)
    (ε : ℝ) (hq : 2≤Fintype.card K) (hε : ε≤1-(Fintype.card K:ℝ)⁻¹)
    (herr : ∀ j, (∑ s,weight s*(1-∑ x : X i,∑ l : L,
      if D.output C M off j (Function.update (context s) i x)=guess s j l
        then uniform (X i) x*enc s x l else 0))≤ε),
    (Module.finrank K (localRows C M i):ℝ)*
      (Real.log (Fintype.card K)-fanoTerm (Fintype.card K) ε)≤Real.log (Fintype.card L)

def Frozen_controlled_classical_central : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)] [∀ i,Fintype (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) (off : A→Plant X) (D : Designated C M)
    {S L : Type} [Fintype S] [Fintype L] [DecidableEq L]
    (weight : S→ℝ) (hw : ∀ s,0≤weight s) (hw1 : ∑ s,weight s=1)
    (enc : S→Plant X→L→ℝ)
    (he : ∀ s x l,0≤enc s x l) (he1 : ∀ s x,∑ l,enc s x l=1)
    (guess : S→Fin (Module.finrank K (predictRows C M))→L→K)
    (ε : ℝ) (hq : 2≤Fintype.card K) (hε : ε≤1-(Fintype.card K:ℝ)⁻¹)
    (herr : ∀ j, (∑ s,weight s*(1-∑ x : Plant X,∑ l : L,
      if D.output C M off j x=guess s j l then uniform (Plant X) x*enc s x l else 0))≤ε),
    (Module.finrank K (predictRows C M):ℝ)*
      (Real.log (Fintype.card K)-fanoTerm (Fintype.card K) ε)≤Real.log (Fintype.card L)

def Frozen_controlled_quantum_local : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)] [∀ i,Fintype (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) (off : A→Plant X) (D : Designated C M) (i : I)
    {S B H : Type} [Fintype S] [Fintype B] [DecidableEq B]
    [Fintype H] [DecidableEq H] {d : ℕ} (hd : 0<d)
    (ρ : X i→Density d)
    (weight : S→ℝ) (hw : ∀ s,0≤weight s) (hw1 : ∑ s,weight s=1)
    (context : S→Plant X)
    (σ : S→Matrix B B ℂ) (hσ : ∀ s,(σ s).PosSemidef) (hσ1 : ∀ s,(σ s).trace=1)
    (T : Fin (Module.finrank K (predictRows C M)) →
      Matrix (Fin d × B) (Fin d × B) ℂ →ₗ[ℂ] Matrix H H ℂ)
    (hT : ∀ j,IsKrausCPTP (T j))
    (E : Fin (Module.finrank K (predictRows C M))→MatrixMeasurement K H)
    (ε : ℝ) (hq : 2≤Fintype.card K) (hε : ε≤1-(Fintype.card K:ℝ)⁻¹)
    (herr : ∀ j,1-∑ x : X i,uniform (X i) x*(∑ s,weight s*
      ((T j (Matrix.preparationMap (σ s) (ρ x).mat)) *
        (E j).effect (D.output C M off j (Function.update (context s) i x))).trace.re)≤ε),
    (Module.finrank K (localRows C M i):ℝ)*
      (Real.log (Fintype.card K)-fanoTerm (Fintype.card K) ε)≤Real.log d

def Frozen_controlled_quantum_central : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)] [∀ i,Fintype (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) (off : A→Plant X) (D : Designated C M)
    {H : Type} [Fintype H] [DecidableEq H] {d : ℕ} (hd : 0<d)
    (ρ : Plant X→Density d)
    (T : Fin (Module.finrank K (predictRows C M)) →
      Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix H H ℂ)
    (hT : ∀ j,IsKrausCPTP (T j))
    (E : Fin (Module.finrank K (predictRows C M))→MatrixMeasurement K H)
    (ε : ℝ) (hq : 2≤Fintype.card K) (hε : ε≤1-(Fintype.card K:ℝ)⁻¹)
    (herr : ∀ j,1-∑ x : Plant X,uniform (Plant X) x*
      ((T j (ρ x).mat)*(E j).effect (D.output C M off j x)).trace.re≤ε),
    (Module.finrank K (predictRows C M):ℝ)*
      (Real.log (Fintype.card K)-fanoTerm (Fintype.card K) ε)≤Real.log d
end Nightfall.GSP.Predictive

namespace Nightfall.GSP.Predictive
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.AffineInformation Nightfall.GSP.Information Nightfall.GSP.Fano Nightfall.GSP.QuantumRAC Nightfall.GSP.Noisy

def Frozen_short_at_dimension : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) [FiniteDimensional K (Plant X)],
    shortSpace C M (Module.finrank K (Plant X))=predictRows C M

def Frozen_finite_experiment_basis : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) [Fintype K] [DecidableEq K]
    [∀ i,Fintype (X i)] [FiniteDimensional K (Plant X)],
    ∃ b : Module.Basis (Fin (Module.finrank K (predictRows C M))) K (predictRows C M),
      ∀ j,∃ (i : I) (g : X i→ₗ[K] K),g∈C i ∧
        ∃ w : List A,w.length≤Module.finrank K (Plant X) ∧
          (b j).val=(g.comp (readBlock i)).comp (wordLinear M w)
end Nightfall.GSP.Predictive

namespace Nightfall.GSP.Fano
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.AffineInformation Nightfall.GSP.Information Nightfall.GSP.Fano Nightfall.GSP.QuantumRAC Nightfall.GSP.Noisy

def Frozen_transcript_tv_output_error : Prop :=
  ∀ {T A : Type} [Fintype T]
    (p q : T → ℝ) (read : T → A) (a : A) (ε : ℝ)
    (hp : ∑ t,p t=1) (hq : ∑ t,q t=1)
    (hexact : eventMass p (fun t=>read t=a)=1)
    (h : tv p q≤ε),
    1-eventMass q (fun t=>read t=a)≤ε

def Frozen_average_transcript_tv_output_error : Prop :=
  ∀ {X T A : Type} [Fintype X] [Fintype T]
    (w : X→ℝ) (hw : ∀ x,0≤w x) (hw1 : ∑ x,w x=1)
    (p q : X→T→ℝ) (read : T→A) (a : X→A) (ε : ℝ)
    (hp : ∀ x,∑ t,p x t=1) (hq : ∀ x,∑ t,q x t=1)
    (hexact : ∀ x,eventMass (p x) (fun t=>read t=a x)=1)
    (h : ∀ x,tv (p x) (q x)≤ε),
    (∑ x,w x*(1-eventMass (q x) (fun t=>read t=a x)))≤ε

def Frozen_random_access_in_bits : Prop :=
  ∀ (q r L : ℕ) (ε : ℝ)
    (h : (r:ℝ)*(Real.log q-fanoTerm q ε)≤Real.log L),
    (r:ℝ)*(Real.log q/Real.log 2-binaryEntropy ε/Real.log 2-
      ε*(Real.log (q-1:ℕ)/Real.log 2))≤Real.log L/Real.log 2

def Frozen_fano_at_zero : Prop :=
  ∀ (q : ℕ),
    fanoTerm q 0=0

def Frozen_zero_error_cardinality : Prop :=
  ∀ (q r L : ℕ) (hq : 0<q) (hL : 0<L)
    (h : (r:ℝ)*(Real.log q-fanoTerm q 0)≤Real.log L),
    q^r≤L
end Nightfall.GSP.Fano

namespace Nightfall.GSP.Activation
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.AffineInformation Nightfall.GSP.Information Nightfall.GSP.Fano Nightfall.GSP.QuantumRAC Nightfall.GSP.Noisy

def Frozen_arbitrary_seed_finite_table : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {R : Type}
    (σ : I ≃ I) (head : I) (τ : ℕ) (π : R→List F→Action),
    ∃ T : R→PolicyTable τ,
      (∀ r s, history σ head (expandPolicy τ (T r)) τ s =
        history σ head (π r) τ s) ∧
      (∀ r s t,t<τ→ recordedAction σ head (expandPolicy τ (T r)) s t =
        recordedAction σ head (π r) s t)
end Nightfall.GSP.Activation

namespace Nightfall.GSP.Examples
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.AffineInformation Nightfall.GSP.Information Nightfall.GSP.Fano Nightfall.GSP.QuantumRAC Nightfall.GSP.Noisy

def Frozen_star_wyner_uniform : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] {J : Type} [Fintype J] [DecidableEq J] (L : Type) [Field L] [Module L V] (j₀ : J),
    conditionalWyner (fun x : Option J→V=>starLabel (starPack x))
      (uniform (Option J→V)) =
      ((Fintype.card J:ℝ)-1)*Real.log (Fintype.card V)

def Frozen_cancel_wyner_uniform : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] {J : Type} [Fintype J] [DecidableEq J] (L : Type) [Field L] [Module L V],
    conditionalWyner (fun x : Sum (Fin 3) J→V=>cancelLabel (cancelPack x))
      (uniform (Sum (Fin 3) J→V)) = Real.log (Fintype.card V)
end Nightfall.GSP.Examples

namespace Nightfall.GSP.Examples
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.AffineInformation Nightfall.GSP.Information Nightfall.GSP.Fano Nightfall.GSP.QuantumRAC Nightfall.GSP.Noisy

def Frozen_uniform_invariant_of_bijective : Prop :=
  ∀ {T : Type} [Fintype T] [DecidableEq T]
    (step : T→T) (h : Function.Bijective step),
    sliceMass step (uniform T)=uniform T

def Frozen_injective_edge_width : Prop :=
  ∀ {S W R : Type} [Fintype S] [Fintype W]
    (send : S→W) (recv : W→R) (target : S→R)
    (hi : Function.Injective target) (h : ∀ s,recv (send s)=target s),
    Fintype.card S≤Fintype.card W
end Nightfall.GSP.Examples

namespace Nightfall.GSP.Examples
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.AffineInformation Nightfall.GSP.Information Nightfall.GSP.Fano Nightfall.GSP.QuantumRAC Nightfall.GSP.Noisy

def Frozen_cancellation_characteristic_period_52 : Prop :=
  ∀ {J K : Type} [Fintype J] [Field K] (n : ℕ) (hn : 0<n) (ell : ℕ)
    [CharP K ell] [Fact ell.Prime] (s : CancelState J (Reg (K:=K) n)),
    iterStep cancelStep s (ell^Nat.clog ell 4)=s
end Nightfall.GSP.Examples
end
