import GSPQuantumAttainment
import GSPRingExample
import GSPExactExampleCompletion
import GSPAccessOperational
import GSPLinearClauseCompletion
import GSPInstrumentEndpoints

open scoped BigOperators InnerProductSpace
noncomputable section

namespace Nightfall.GSP.Manuscript
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Quantum Nightfall.GSP.Examples
open Nightfall.GEv6 Nightfall.GSP.Information
def Frozen_strong_basis_attainment_64 : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
    {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X)
    [∀ i,Fintype (C i →ₗ[K] K)] [∀ i,DecidableEq (C i →ₗ[K] K)]
    [∀ i,FiniteDimensional K (X i)]
    [∀ i,Fintype (leastRows C M i →ₗ[K] K)] [∀ i,DecidableEq (leastRows C M i →ₗ[K] K)],
    StrongBasisAttainment64 C M off

def Frozen_weak_basis_attainment_65 : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
    {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X)
    [∀ i,Fintype (C i →ₗ[K] K)] [∀ i,DecidableEq (C i →ₗ[K] K)]
    [∀ i,FiniteDimensional K (X i)]
    [∀ i,Fintype (localRows C M i →ₗ[K] K)] [∀ i,DecidableEq (localRows C M i →ₗ[K] K)],
    WeakBasisAttainment65 C M off

def Frozen_weak_edge_36 : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
    [∀ i,FiniteDimensional K (X i)] {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X),
    WeakEdge36 C M off

def Frozen_strong_feedback_39 : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
    [∀ i,FiniteDimensional K (X i)] {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X),
    StrongFeedback39 C M off

def Frozen_lifted_record_minima_53 : Prop :=
  ∀ {K : Type} [Field K] [Fintype K]
    (k n d : ℕ) (hk : 1≤k) (hn : 1≤n) (hd : 2≤d),
    let J := Fin k
    let H := Fin (d-1)
    let V := Fin n→K
    let W := LocalLift H V
    let q := Fintype.card K
    (∀ (T : Type) [Fintype T] (e : CancelState J W→T) (pred : T→ℕ→V),
      (∀ s t,pred (e s) t=(iterStep liftCancel s t).c.1) →
      q^(2*n)≤Fintype.card T) ∧
    (∀ (C A B : Type) [Fintype C] [Fintype A] [Fintype B]
      (Z : J→Type) [∀ j,Fintype (Z j)]
      (ec : W→C) (ea : W→A) (eb : W→B) (ex : (j : J)→W→Z j)
      (pred : C→A→B→((j : J)→Z j)→ℕ→V),
      (∀ s t,pred (ec s.c) (ea s.a) (eb s.b) (fun j=>ex j (s.x j)) t=
        (iterStep liftCancel s t).c.1) →
      q^(3*n)≤Fintype.card C*Fintype.card A*Fintype.card B*∏ j,Fintype.card (Z j)) ∧
    (∀ (s : CancelState J W) t,
      (iterStep cancelLabelStep (cancelLabel (publicState s)) t).1=(iterStep liftCancel s t).c.1) ∧
    (∀ (s : CancelState J W) t,
      (iterStep cancelWeak (s.c.1,s.a.1,s.b.1) t).1=(iterStep liftCancel s t).c.1) ∧
    Fintype.card (V×V)=q^(2*n) ∧ Fintype.card (V×V×V)=q^(3*n)

end Nightfall.GSP.Manuscript

namespace Nightfall.GSP.NoisyHistory
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.Noisy
def Frozen_noisy_central_minimum : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {T : Type} [Fintype T]
    (η : ℝ) (hη : η<1/2) (e : Flat J n→T)
    (pred : T→List (V n×Unit)→V n→ℝ)
    (hp : ∀ s w final,pred (e s) w final=
      wordLaw (fun (_ : Unit)=>noisyLaw η) center w final s),
    2^(2*n)≤Fintype.card T

def Frozen_noisy_weak_minimum : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {Z : Node J→Type} [∀ i,Fintype (Z i)]
    (η : ℝ) (hη : η<1/2) (e : (i : Node J)→V n→Z i)
    (pred : Plant Z→List (V n×Unit)→V n→ℝ)
    (hp : ∀ s w final,pred (encode e s) w final=
      wordLaw (fun (_ : Unit)=>noisyLaw η) center w final s),
    (Function.Injective (e .c)) ∧ (Function.Injective (e .a)) ∧
    (Function.Injective (e .b))

end Nightfall.GSP.NoisyHistory

namespace Nightfall.GSP.Fano
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation
def Frozen_access_error_event : Prop :=
  ∀ {A M : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [DecidableEq M] {r : ℕ}
    (p : (Fin r → A) × M → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x,p x=1)
    (guess : Fin r → M → A) (i : Fin r),
    accessError p guess i =
      1 - ∑ z, if z.1 i=guess i z.2 then p z else 0

def Frozen_actual_kernel_access : Prop :=
  ∀ {A M : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [DecidableEq M] {r : ℕ}
    {X S : Type}
    [Fintype X] [Nonempty X] [Fintype S]
    (weight : S → ℝ) (hw : ∀ s,0≤weight s) (hw1 : ∑ s,weight s=1)
    (read : X → (Fin r → A))
    (hread : sliceMass read (uniform X)=uniform (Fin r → A))
    (encode : S → X → M → ℝ)
    (he : ∀ s x m,0≤encode s x m) (he1 : ∀ s x,∑ m,encode s x m=1)
    (guess : S → Fin r → M → A) (ε : ℝ)
    (hq : 2≤Fintype.card A) (hε : ε≤1-(Fintype.card A:ℝ)⁻¹)
    (herr : ∀ i,
      (∑ s,weight s*(1-∑ x : X,∑ m : M,
        if read x i=guess s i m then uniform X x*encode s x m else 0))≤ε),
    (r:ℝ)*(Real.log (Fintype.card A)-fanoTerm (Fintype.card A) ε)≤
      Real.log (Fintype.card M)

end Nightfall.GSP.Fano

namespace Nightfall.GSP.RingExample
def Frozen_ring_trace_iff : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (prev : I → I) (hn : 0<n)
    (x y : I → Local n),
    (∀ w,records (run (step prev hn) w x)=records (run (step prev hn) w y)) ↔
      labels x=labels y

def Frozen_ring_central_lower : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (prev : I → I) (hn : 0<n)
    {T : Type} [Fintype T]
    (e : (I → Local n) → T) (read0 read1 : T → I → F)
    (h0 : ∀ x,read0 (e x)=records x)
    (h1 : ∀ x,read1 (e x)=records (step prev hn 0 x)),
    4^Fintype.card I ≤ Fintype.card T

def Frozen_ring_local_lower : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (prev : I → I) (hn : 0<n)
    {Z : I → Type} [∀ i,Fintype (Z i)]
    (e : (i : I) → Local n → Z i)
    (read0 read1 : Plant Z → I → F)
    (h0 : ∀ x,read0 (fun i=>e i (x i))=records x)
    (h1 : ∀ x,read1 (fun i=>e i (x i))=records (step prev hn 0 x)),
    ∀ i,4 ≤ Fintype.card (Z i)

def Frozen_ring_strong_lower : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (prev : I → I) (hn : 0<n)
    {Z : I → Type} [∀ i,Fintype (Z i)]
    (e : (i : I) → Local n → Z i)
    (next : (I → F) → Plant Z → Plant Z) (out : Plant Z → I → F)
    (hnext : ∀ a x,next a (fun i=>e i (x i))=fun i=>e i (step prev hn a x i))
    (hout : ∀ x,out (fun i=>e i (x i))=records x),
    ∀ i,4 ≤ Fintype.card (Z i)

def Frozen_ring_edge_lower : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (prev : I → I)
    {W : Type} [Fintype W] (i : I) (hne : prev i≠i)
    (send : Reduced → W) (recv : Reduced → W → F → Reduced)
    (h : ∀ z a,recv (z i) (send (z (prev i))) (a i)=reducedStep prev a z i),
    2 ≤ Fintype.card W

def Frozen_ring_cardinality_saving : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (n : ℕ)
    (hn : 1≤n),
    Fintype.card (I → Local n)=Fintype.card (I → Reduced)*2^(Fintype.card I*(n-1))

end Nightfall.GSP.RingExample

end
