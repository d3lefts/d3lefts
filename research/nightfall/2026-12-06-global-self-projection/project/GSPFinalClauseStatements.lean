import GSPArbitraryPriorSplit
import GSPHammingAttainment
import GSPBasisExperiments
import GSPQuantumOperational
import GSPInterfaceMinima

open scoped BigOperators
noncomputable section

namespace Nightfall.GSP.Information
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.Predictive
def Frozen_wyner_common_split : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
    {Z : Type} [Fintype Z] [DecidableEq Z]
    (p : Plant X → ℝ) (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (z : Plant X → Z)
    (hmove : ∀ x y,0<p x → 0<p y → (∃ i,∀ j,j≠i → x j=y j) → z x=z y),
    wyner p=entropy (sliceMass z p)+conditionalWyner z p

def Frozen_conditional_wyner_common_split : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
    {Z Y : Type}
    [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    (p : Plant X → ℝ) (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (y : Plant X → Y) (z : Plant X → Z)
    (hmove : ∀ x x',y x=y x' → 0<p x → 0<p x' →
      (∃ i,∀ j,j≠i → x j=x' j) → z x=z x'),
    conditionalWyner y p =
      ∑ k,sliceMass y p k*(entropy (sliceMass z (conditionalMass y p k))+
        conditionalWyner z (conditionalMass y p k))

def Frozen_predictive_arbitrary_prior_split : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] {K : Type} [Field K] [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)] {A : Type} (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i) [Fintype (predictRows C M →ₗ[K] K)] [DecidableEq (predictRows C M →ₗ[K] K)] [∀ i,Fintype (localRows C M i →ₗ[K] K)] [∀ i,DecidableEq (localRows C M i →ₗ[K] K)]
    (p : Plant X → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1),
    let y := fun x : Plant X=>rowEvalMap (predictRows C M) x
    let z := fun x : Plant X=>fun i=>rowEvalMap (localRows C M i) (x i)
    conditionalWyner y p=
      ∑ k,sliceMass y p k*(entropy (sliceMass z (conditionalMass y p k))+
        conditionalWyner z (conditionalMass y p k))

end Nightfall.GSP.Information
namespace Nightfall.GSP.StarPrediction
def Frozen_hamming_prefix_attainment_55 : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J]
    (j : J) (n b : ℕ) (hn : 0<n) (hb : b≤n),
    (∑ i : Fin n,coordinateError (J:=J) n b hb i)/(n:ℝ)=
      ((n-b:ℕ):ℝ)/(2*(n:ℝ))

end Nightfall.GSP.StarPrediction
namespace Nightfall.GSP.Predictive
open Nightfall.GSP.Linear Nightfall.GSP.AffineInformation Nightfall.GEv6
def Frozen_local_basis_experiments : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)] [∀ i,Fintype (X i)] {A : Type}
    (C : DualTuple K X)
    (M : A→(i j : I)→X j→ₗ[K] X i) (i : I),
    ∃ (b : Module.Basis (Fin (Module.finrank K (localRows C M i))) K (localRows C M i)),
      (∀ j,∃ (l : I) (g : X l→ₗ[K] K),g∈C l ∧
        ∃ w : List A, (b j).val=restrictMap i ((g.comp (readBlock l)).comp (wordLinear M w))) ∧
      (∃ E : X i→ₗ[K] (Fin (Module.finrank K (localRows C M i))→K), (∀ x j,E x j=(b j).val x) ∧
        Function.Surjective E ∧
        sliceMass E (uniform (X i))=uniform (Fin (Module.finrank K (localRows C M i))→K))

def Frozen_local_basis_from_global : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)] [∀ i,Fintype (X i)] {A : Type}
    (C : DualTuple K X)
    (M : A→(i j : I)→X j→ₗ[K] X i) (i : I)
    (b : Module.Basis (Fin (Module.finrank K (predictRows C M))) K (predictRows C M)),
    ∃ (E : X i→ₗ[K] (Fin (Module.finrank K (localRows C M i))→K))
      (pick : Fin (Module.finrank K (localRows C M i)) →
        Fin (Module.finrank K (predictRows C M))),
      (∀ x j,E x j=restrictMap i (b (pick j)).val x) ∧
      sliceMass E (uniform (X i))=uniform (Fin (Module.finrank K (localRows C M i))→K)

def Frozen_central_basis_experiments : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)] [∀ i,Fintype (X i)] {A : Type}
    (C : DualTuple K X)
    (M : A→(i j : I)→X j→ₗ[K] X i),
    ∃ b : Module.Basis (Fin (Module.finrank K (predictRows C M))) K (predictRows C M),
      (∀ j,∃ (l : I) (g : X l→ₗ[K] K),g∈C l ∧
        ∃ w : List A,(b j).val=(g.comp (readBlock l)).comp (wordLinear M w)) ∧
      (∃ E : Plant X→ₗ[K] (Fin (Module.finrank K (predictRows C M))→K),
        (∀ x j,E x j=(b j).val x) ∧ Function.Surjective E ∧
        sliceMass E (uniform (Plant X))=uniform (Fin (Module.finrank K (predictRows C M))→K))

def Frozen_local_experiment_offset : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)] [∀ i,Fintype (X i)] {A : Type}
    (M : A→(i j : I)→X j→ₗ[K] X i)
    (off : A→Plant X) (i l : I) (g : X l→ₗ[K] K)
    (w : List A) (x : Plant X),
    g (run (networkStep M off) w x l) =
      restrictMap i ((g.comp (readBlock l)).comp (wordLinear M w)) (x i) +
        g (run (networkStep M off) w (Function.update x i 0) l)

end Nightfall.GSP.Predictive
namespace Nightfall.GSP.QuantumRAC
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
open Matrix Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation Nightfall.GSP.Fano
def Frozen_quantum_uniform_image_access : Prop :=
  ∀ {X A : Type} [Fintype X] [Nonempty X]
    [Fintype A] [DecidableEq A] [Nonempty A] {d r : ℕ}
    (hq : 2 ≤ Fintype.card A) (hd : 0 < d)
    (read : X → (Fin r → A))
    (hread : sliceMass read (uniform X)=uniform (Fin r → A))
    (ρ : X → Density d) (E : Fin r → Measurement A d) (ε : ℝ)
    (hε : ε≤1-(Fintype.card A:ℝ)⁻¹)
    (herr : ∀ i,1-∑ x,uniform X x*born (ρ x) (E i) (read x i)≤ε),
    (r:ℝ)*(Real.log (Fintype.card A)-fanoTerm (Fintype.card A) ε)≤Real.log d

def Frozen_quantum_product_plant_access : Prop :=
  ∀ {X A S B H : Type}
    [Fintype X] [Nonempty X] [Fintype A] [DecidableEq A] [Nonempty A]
    [AddGroup A] [Fintype S] [Fintype B] [DecidableEq B]
    [Fintype H] [DecidableEq H] {d r : ℕ}
    (hq : 2≤Fintype.card A) (hd : 0<d)
    (read : X → Fin r → A)
    (hread : sliceMass read (uniform X)=uniform (Fin r → A))
    (ρ : X → Density d) (w : S → ℝ) (hw : ∀ s,0≤w s) (hw1 : ∑ s,w s=1)
    (σ : S → Matrix B B ℂ) (hσ : ∀ s,(σ s).PosSemidef) (hσ1 : ∀ s,(σ s).trace=1)
    (T : Fin r → Matrix (Fin d × B) (Fin d × B) ℂ →ₗ[ℂ] Matrix H H ℂ)
    (hT : ∀ i,IsKrausCPTP (T i))
    (E : Fin r → MatrixMeasurement A H) (off : S → Fin r → A)
    (ε : ℝ) (hε : ε≤1-(Fintype.card A:ℝ)⁻¹)
    (herr : ∀ i,1-∑ x,uniform X x*(∑ s,w s*
      ((T i (Matrix.preparationMap (σ s) (ρ x).mat)) *
        (E i).effect (read x i+off s i)).trace.re)≤ε),
    (r:ℝ)*(Real.log (Fintype.card A)-fanoTerm (Fintype.card A) ε)≤Real.log d

def Frozen_localMeasurement_born : Prop :=
  ∀ {A B H : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Fintype H] [DecidableEq H] {d : ℕ}
    (σ : Matrix B B ℂ) (hσ : σ.PosSemidef) (hσ1 : σ.trace=1)
    (T : Matrix (Fin d × B) (Fin d × B) ℂ →ₗ[ℂ] Matrix H H ℂ)
    (hT : IsKrausCPTP T) (E : MatrixMeasurement A H)
    (ρ : Density d) (a : A),
    born ρ (localMeasurement σ hσ hσ1 T hT E) a=
      (T (Matrix.preparationMap σ ρ.mat)*E.effect a).trace.re

end Nightfall.GSP.QuantumRAC
namespace Nightfall.GSP.Activation
def Frozen_restricted_central_minimum : Prop :=
  ∀ (n : ℕ) (hn : 0<n)
    {T : Type} [Fintype T]
    (e : State (Fin n)→T) (p : T→RWords→ℕ→F)
    (hp : ∀ s m t,p (e s) m t=restrictedObs n hn s m t),
    2^2≤Fintype.card T

def Frozen_broken_central_minimum : Prop :=
  ∀ (n : ℕ) (hn : 0<n)
    {T : Type} [Fintype T]
    (e : State (Fin n)→T) (p : T→BWords→ℕ→F)
    (hp : ∀ s m t,p (e s) m t=brokenObs n hn s m t),
    2^(n+2)≤Fintype.card T

def Frozen_full_central_minimum : Prop :=
  ∀ (n : ℕ) (hn : 0<n)
    {T : Type} [Fintype T]
    (e : State (Fin n)→T) (p : T→FWords→ℕ→F)
    (hp : ∀ s m t,p (e s) m t=fullObs n hn s m t),
    2^(n+3)≤Fintype.card T

def Frozen_restricted_central_attains : Prop :=
  ∀ (n : ℕ) (hn : 0<n),
    ∃ p : (F×F)→RWords→ℕ→F,
      ∀ s m t,p (restrictedLabel s) m t=restrictedObs n hn s m t

def Frozen_broken_central_attains : Prop :=
  ∀ (n : ℕ) (hn : 0<n),
    ∃ p : (F×F×(Fin n→F))→BWords→ℕ→F,
      ∀ s m t,p (brokenLabel s) m t=brokenObs n hn s m t

def Frozen_broken_product_minimum : Prop :=
  ∀ (n : ℕ) (hn : 0<n) {C A B Z : Type} (ec : F→C) (ea : F→A) (eb : F→B) (ex : (Fin n→F)→Z)
    (p : C→A→B→Z→BWords→ℕ→F)
    (hp : ∀ s m t,p (ec s.c) (ea s.a) (eb s.b) (ex s.x) m t=
      brokenObs n hn s m t),
    Function.Injective ec ∧ Function.Injective ea ∧ Function.Injective eb ∧
      Function.Injective ex

def Frozen_restricted_strong_minimum : Prop :=
  ∀ (n : ℕ) (hn : 0<n) {C A B Z : Type} (ec : F→C) (ea : F→A) (eb : F→B) (ex : (Fin n→F)→Z)
    (hc : Function.Injective ec)
    (hstep : ∀ s z : State (Fin n),
      ec s.c=ec z.c → ea s.a=ea z.a → eb s.b=eb z.b → ex s.x=ex z.x →
      let s' := step (cycle n hn) (cycleHead n hn) (restrictedAction 0) s
      let z' := step (cycle n hn) (cycleHead n hn) (restrictedAction 0) z
      ec s'.c=ec z'.c ∧ ea s'.a=ea z'.a ∧ eb s'.b=eb z'.b ∧ ex s'.x=ex z'.x),
    Function.Injective ec ∧ Function.Injective ea ∧ Function.Injective eb ∧
      Function.Injective ex

end Nightfall.GSP.Activation
end
