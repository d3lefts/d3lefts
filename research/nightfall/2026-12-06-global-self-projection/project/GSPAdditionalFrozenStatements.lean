import GSPActualAccess
import GSPStarPrediction
import GSPNoisyHistory
import GSPAutonomousEndpoint
import GSPMilestoneEndpoints
import GSPHammingEndpoint
import GSPLiftEndpoint

open scoped BigOperators

noncomputable section

namespace Nightfall.GSP.Fano
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation

/-- Literal proposition frozen from GSPActualAccess; separate from its proof. -/
def Frozen_access_error_mem : Prop :=
  ∀ {A M : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [DecidableEq M] {r : ℕ} (p : (Fin r → A) × M → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1) (guess : Fin r → M → A) (i : Fin r),
    accessError p guess i ∈ Set.Icc (0:ℝ) 1

/-- Literal proposition frozen from GSPActualAccess; separate from its proof. -/
def Frozen_access_coordinate_fano : Prop :=
  ∀ {A M : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [DecidableEq M] {r : ℕ} (p : (Fin r → A) × M → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1) (guess : Fin r → M → A) (i : Fin r),
    (∑ m,accessMessage p m*entropy (accessCoordinate p i m)) ≤
      fanoTerm (Fintype.card A) (accessError p guess i)

/-- Literal proposition frozen from GSPActualAccess; separate from its proof. -/
def Frozen_actual_access_sum : Prop :=
  ∀ {A M : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [DecidableEq M] {r : ℕ} (p : (Fin r → A) × M → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (hunif : sliceMass Prod.fst p=uniform (Fin r → A))
    (guess : Fin r → M → A),
    (r:ℝ)*Real.log (Fintype.card A) -
      ∑ i,fanoTerm (Fintype.card A) (accessError p guess i) ≤
      Real.log (Fintype.card M)

/-- Literal proposition frozen from GSPActualAccess; separate from its proof. -/
def Frozen_actual_access_side : Prop :=
  ∀ {A M : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [DecidableEq M] {r : ℕ} {S : Type} [Fintype S]
    (weight : S → ℝ) (hw : ∀ s,0≤weight s) (hw1 : ∑ s,weight s=1)
    (p : S → (Fin r → A) × M → ℝ)
    (hp : ∀ s x,0≤p s x) (hp1 : ∀ s,∑ x,p s x=1)
    (hunif : ∀ s,sliceMass Prod.fst (p s)=uniform (Fin r → A))
    (guess : S → Fin r → M → A),
    (r:ℝ)*Real.log (Fintype.card A) -
      ∑ i,fanoTerm (Fintype.card A)
        (∑ s,weight s*accessError (p s) (guess s) i) ≤
      Real.log (Fintype.card M)

/-- Literal proposition frozen from GSPActualAccess; separate from its proof. -/
def Frozen_actual_access_common_error : Prop :=
  ∀ {A M : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [DecidableEq M] {r : ℕ} {S : Type} [Fintype S]
    (weight : S → ℝ) (hw : ∀ s,0≤weight s) (hw1 : ∑ s,weight s=1)
    (p : S → (Fin r → A) × M → ℝ)
    (hp : ∀ s x,0≤p s x) (hp1 : ∀ s,∑ x,p s x=1)
    (hunif : ∀ s,sliceMass Prod.fst (p s)=uniform (Fin r → A))
    (guess : S → Fin r → M → A) (ε : ℝ)
    (hq : 2≤Fintype.card A) (hε : ε≤1-(Fintype.card A:ℝ)⁻¹)
    (herr : ∀ i,(∑ s,weight s*accessError (p s) (guess s) i)≤ε),
    (r:ℝ)*(Real.log (Fintype.card A)-fanoTerm (Fintype.card A) ε) ≤
      Real.log (Fintype.card M)

end Nightfall.GSP.Fano

namespace Nightfall.GSP.StarPrediction
open Finset

/-- Literal proposition frozen from GSPStarPrediction; separate from its proof. -/
def Frozen_success_split : Prop :=
  ∀ {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] [AddCommGroup V] {C : Type} {Z : J → Type} (ec : V → C)
    (ea : (j : J) → V → Z j) (pred : C → ((j : J) → Z j) → V) (j : J),
    success ec ea pred =
      (∑ c : V, ∑ v : {i : J // i ≠ j} → V, ∑ u : V,
        if pred (ec c) (fun i => ea i (fill j v u i)) =
          c + ∑ i,fill j v u i then 1 else 0) /
        ((Fintype.card V : ℝ) * Fintype.card ({i : J // i ≠ j} → V) * Fintype.card V)

/-- Literal proposition frozen from GSPStarPrediction; separate from its proof. -/
def Frozen_context_bound : Prop :=
  ∀ {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] [AddCommGroup V] {C : Type} {Z : J → Type} [∀ j,Fintype (Z j)]
    (ec : V → C) (ea : (i : J) → V → Z i)
    (pred : C → ((i : J) → Z i) → V)
    (j : J) (c : V) (v : {i : J // i ≠ j} → V),
    (∑ u : V, if pred (ec c) (fun i => ea i (fill j v u i)) =
      c + ∑ i,fill j v u i then (1:ℝ) else 0) ≤ Fintype.card (Z j)

/-- Literal proposition frozen from GSPStarPrediction; separate from its proof. -/
def Frozen_branch_bound : Prop :=
  ∀ {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] [AddCommGroup V] {C : Type} {Z : J → Type} [∀ j,Fintype (Z j)]
    (ec : V → C) (ea : (i : J) → V → Z i)
    (pred : C → ((i : J) → Z i) → V) (j : J),
    success ec ea pred ≤ (Fintype.card (Z j) : ℝ) / Fintype.card V

/-- Literal proposition frozen from GSPStarPrediction; separate from its proof. -/
def Frozen_randomized_branch_bound : Prop :=
  ∀ {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] [AddCommGroup V] {R C : Type} [Fintype R] {Z : J → Type}
    [∀ j,Fintype (Z j)] (p : R → ℝ) (hp : ∀ r,0≤p r) (hp1 : ∑ r,p r=1)
    (ec : R → V → C) (ea : R → (j : J) → V → Z j)
    (pred : R → C → ((j : J) → Z j) → V) (j : J),
    (∑ r,p r*success (ec r) (ea r) (pred r)) ≤
      (Fintype.card (Z j):ℝ)/Fintype.card V

/-- Literal proposition frozen from GSPStarPrediction; separate from its proof. -/
def Frozen_binary_star_budget : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {R C : Type} [Fintype R] {Z : J → Type}
    [∀ j,Fintype (Z j)] (n : ℕ) (b : J → ℕ)
    (hcard : ∀ j,Fintype.card (Z j)≤2^(b j))
    (p : R → ℝ) (hp : ∀ r,0≤p r) (hp1 : ∑ r,p r=1)
    (ec : R → (Fin n→ZMod 2) → C)
    (ea : R → (j : J) → (Fin n→ZMod 2) → Z j)
    (pred : R → C → ((j : J) → Z j) → (Fin n→ZMod 2)),
    ∀ j, (∑ r,p r*success (ec r) (ea r) (pred r)) ≤
      ((2:ℝ)^(b j))/2^n

/-- Literal proposition frozen from GSPStarPrediction; separate from its proof. -/
def Frozen_prefix_context_count : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {P T : Type} [AddCommGroup P] [AddCommGroup T] [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T] (j : J) (c : P×T)
    (v : {i : J // i≠j} → P×T),
    (∑ u : P×T, if prefixPredict c (fun i => (fill j v u i).1) =
        c + ∑ i,fill j v u i then (1:ℝ) else 0) = Fintype.card P

/-- Literal proposition frozen from GSPStarPrediction; separate from its proof. -/
def Frozen_prefix_attainment : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {P T : Type} [AddCommGroup P] [AddCommGroup T] [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T] (j : J),
    success (id : P×T → P×T) (fun (_ : J) (x : P×T) => x.1)
      prefixPredict = 1/(Fintype.card T:ℝ)

/-- Literal proposition frozen from GSPStarPrediction; separate from its proof. -/
def Frozen_success_relabel : Prop :=
  ∀ {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] [AddCommGroup V] {U : Type} [Fintype U] [DecidableEq U] [AddCommGroup U] (e : V ≃+ U) {C : Type} {Z : J → Type}
    (ec : U → C) (ea : (j : J) → U → Z j)
    (pred : C → ((j : J) → Z j) → U),
    success (ec ∘ e) (fun j x => ea j (e x)) (fun c z => e.symm (pred c z)) =
      success ec ea pred

/-- Literal proposition frozen from GSPStarPrediction; separate from its proof. -/
def Frozen_binary_prefix_exact : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (j : J) (n b : ℕ) (hb : b≤n),
    let e := binaryPrefixSplit n b hb
    let encode : (j : J) → (Fin n→ZMod 2) → (Fin b→ZMod 2) :=
      fun _ x => (e x).1
    let decode : (Fin n→ZMod 2) → (J→Fin b→ZMod 2) → (Fin n→ZMod 2) :=
      fun c z => e.symm (prefixPredict (e c) z)
    success id encode decode = ((2:ℝ)^b)/2^n

end Nightfall.GSP.StarPrediction

namespace Nightfall.GSP.NoisyHistory
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.Noisy

/-- Literal proposition frozen from GSPNoisyHistory; separate from its proof. -/
def Frozen_flat_cancel_bijective : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {n : ℕ},
    Function.Bijective (cancel : Flat J n → Flat J n)

/-- Literal proposition frozen from GSPNoisyHistory; separate from its proof. -/
def Frozen_noisy_full_support : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} (η : ℝ) (hη : 0<η) (hη' : η<1/2)
    (s y : Flat J n),
    0<noisyLaw η s y

/-- Literal proposition frozen from GSPNoisyHistory; separate from its proof. -/
def Frozen_noisy_column_total : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} (η : ℝ) (y : Flat J n),
    ∑ s,noisyLaw η s y=1

/-- Literal proposition frozen from GSPNoisyHistory; separate from its proof. -/
def Frozen_noisy_uniform_invariant : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} (η : ℝ) (y : Flat J n),
    (∑ s,AffineInformation.uniform (Flat J n) s*noisyLaw η s y)=
      AffineInformation.uniform (Flat J n) y

/-- Literal proposition frozen from GSPNoisyHistory; separate from its proof. -/
def Frozen_central_kernel_push : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} (η : ℝ) (s : Flat J n),
    sliceMass central (noisyLaw η s)=centralKernel (J:=J) η () (central s)

/-- Literal proposition frozen from GSPNoisyHistory; separate from its proof. -/
def Frozen_weak_central_push : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} (η : ℝ) (p : V n × V n × V n),
    sliceMass weakCentral (weakKernel (J:=J) η () p)=
      centralKernel (J:=J) η () (weakCentral p)

/-- Literal proposition frozen from GSPNoisyHistory; separate from its proof. -/
def Frozen_central_words : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} (η : ℝ) (s : Flat J n) (w : List (V n × Unit)) (final : V n),
    wordLaw (fun _ => noisyLaw η) center w final s =
      wordLaw (centralKernel (J:=J) η) Prod.fst w final (central s)

/-- Literal proposition frozen from GSPNoisyHistory; separate from its proof. -/
def Frozen_weak_words : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} (η : ℝ) (s : Flat J n) (w : List (V n × Unit)) (final : V n),
    wordLaw (fun _ => noisyLaw η) center w final s =
      wordLaw (weakKernel (J:=J) η) Prod.fst w final (weak s)

/-- Literal proposition frozen from GSPNoisyHistory; separate from its proof. -/
def Frozen_central_surjective : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {n : ℕ},
    Function.Surjective (central : Flat J n → V n × V n)

/-- Literal proposition frozen from GSPNoisyHistory; separate from its proof. -/
def Frozen_record_law_iff : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} (η : ℝ) (hη : η<1/2) (s t : Flat J n),
    (∀ w final,wordLaw (fun (_ : Unit) => noisyLaw η) center w final s =
      wordLaw (fun (_ : Unit) => noisyLaw η) center w final t) ↔
      central s=central t

end Nightfall.GSP.NoisyHistory

namespace Nightfall.GSP.Manuscript
open Nightfall.GEv6 Nightfall.GSP.Information

/-- Literal proposition frozen from GSPAutonomousEndpoint; separate from its proof. -/
def Frozen_autonomous_record_34 : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {S O : I → Type}
    [∀ i,Fintype (S i)] [∀ i,Nonempty (S i)]
    [∀ i,DecidableEq (S i)] [∀ i,DecidableEq (O i)]
    (K : (i : I) → Plant S → S i → ℝ) (out : (i : I) → S i → O i)
    (N : I → I → Prop)
    (h0 : ∀ i x u,0≤K i x u) (h1 : ∀ i x,∑ u,K i x u=1)
    (hgraph : ∀ i x y,(∀ j,N i j → x j=y j) → K i x=K i y),
    let K0 := fun (_ : Unit) => K
    let L := fun x : Plant S => fun w final =>
      wordLaw (ProductKernel.joint K0) (fun x i=>out i (x i)) w final x
    let E := LawEq L
    let hE := law_equivalence L
    let Q := fun i=>Class E hE i
    ∀ [∀ i,Fintype (Q i)] [∀ i,DecidableEq (Q i)],
      (∀ (Z : I → Type) [∀ i,Fintype (Z i)]
        (enc : (i : I)→S i→Z i)
        (predict : Plant Z → List (Plant O×Unit) → Plant O → ℝ),
        (∀ x,predict (fun i=>enc i (x i))=L x) →
        ∀ i,Fintype.card (Q i)≤Fintype.card (Z i)) ∧
      (∃ r : (i : I)→Q i→S i,
        let e := fun i=>Quotient.mk (contextSetoid E hE i)
        let T := ProductKernel.reduced K0 e r
        let o := fun (z : Plant Q) i=>out i (r i (z i))
        (∀ i z,e i (r i z)=z) ∧
        (∀ i x,out i (r i (e i x))=out i x) ∧
        (∀ z z',0≤T () z z') ∧ (∀ z,∑ z',T () z z'=1) ∧
        (∀ z z',T () z z'=∏ i,sliceMass (e i)
          (K i (ProductKernel.representative r z)) (z' i)) ∧
        (∀ i z z',(∀ j,N i j → z j=z' j) →
          sliceMass (e i) (K i (ProductKernel.representative r z)) =
          sliceMass (e i) (K i (ProductKernel.representative r z'))) ∧
        (∀ w final x,wordLaw T o w final (classMap E hE x)=L x w final))

end Nightfall.GSP.Manuscript

namespace Nightfall.GSP.Manuscript
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.Predictive
open Nightfall.GSP.Information Nightfall.GSP.AffineInformation

/-- Literal proposition frozen from GSPMilestoneEndpoints; separate from its proof. -/
def Frozen_controlled_linear_39 : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
    [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
    {A : Type} (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X)
    [Fintype (predictRows C M →ₗ[K] K)] [DecidableEq (predictRows C M →ₗ[K] K)]
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)],
    LocalMinimum31 C M off ∧ ThreeTierMemory36 C M off ∧
    InformationDecomposition37 C M off ∧
    (∃ rep : (i : I) → (localRows C M i →ₗ[K] K) → X i,
      (∀ i z,rowEvalMap (localRows C M i) (rep i z)=z) ∧
      ∀ (G : Type) (ctrl : G → ((i : I) → (C i →ₗ[K] K)) → A×G)
        (x : Plant X) (g : G) t,
        Feedback.closedObs (networkStep M off) (record C) ctrl (x,g) t =
        Feedback.closedObs (weakStep (networkStep M off)
          (fun i=>rowEvalMap (localRows C M i)) rep)
          (weakOut (record C) rep) ctrl
          ((fun i=>rowEvalMap (localRows C M i) (x i)),g) t)

/-- Literal proposition frozen from GSPMilestoneEndpoints; separate from its proof. -/
def Frozen_nonlinear_memory_73 : Prop :=
  ∀ (n : ℕ) (hn : 1≤n),
    let V := Fin n → ZMod 2
    (∀ s : Examples.NonlinearState V, Examples.nonlinearStep (Examples.nonlinearStep s)=s) ∧
    (∀ s z : Examples.NonlinearState V,
      (∀ t,(Examples.iterStep Examples.nonlinearStep s t).c=
        (Examples.iterStep Examples.nonlinearStep z t).c) ↔
        Examples.nonlinearLabel s=Examples.nonlinearLabel z) ∧
    (∀ (C A B : Type) [Fintype C] [Fintype A] [Fintype B]
      (ec : V→C) (ea : V→A) (eb : ZMod 2→B)
      (pred : C→A→B→ℕ→V),
      (∀ s t,pred (ec s.c) (ea s.a) (eb s.b) t=
        (Examples.iterStep Examples.nonlinearStep s t).c) →
      2^n≤Fintype.card C ∧ 2^n≤Fintype.card A ∧ 2≤Fintype.card B) ∧
    Fintype.card (V×V)=2^(2*n) ∧
    Fintype.card (V×V×ZMod 2)=2^(2*n+1) ∧
    (let s : ℝ := (2:ℝ)⁻¹^n
     ((1+s)/2)*wyner (Arms.law (s/(1+s)) ((1-s)/(1+s)) (s/(1+s))) =
       Fano.binaryEntropy s/2)

/-- Literal proposition frozen from GSPMilestoneEndpoints; separate from its proof. -/
def Frozen_reversible_interfaces_82 : Prop :=
  ∀ (n : ℕ) (hn : 2≤n),
    let h : 0<n := by omega
    let σ := Activation.cycle n h
    let head := Activation.cycleHead n h
    (∀ m, Function.Bijective (Activation.step σ head m)) ∧
    (∀ s z : Activation.State (Fin n),
      (∀ m : ℕ→Activation.F,∀ t,
        (Activation.traj σ head (fun j=>Activation.restrictedAction (m j)) s t).c=
        (Activation.traj σ head (fun j=>Activation.restrictedAction (m j)) z t).c) ↔
        Activation.restrictedLabel s=Activation.restrictedLabel z) ∧
    (∀ s z : Activation.State (Fin n),
      (∀ w u : ℕ→Activation.F,∀ t,
        (Activation.traj σ head (fun j=>Activation.brokenAction (w j) (u j)) s t).c=
        (Activation.traj σ head (fun j=>Activation.brokenAction (w j) (u j)) z t).c) ↔
        Activation.brokenLabel s=Activation.brokenLabel z) ∧
    (∀ s z : Activation.State (Fin n),
      (∀ m : ℕ→Activation.Action,∀ t,
        (Activation.traj σ head m s t).c=(Activation.traj σ head m z t).c) ↔ s=z) ∧
    Function.Surjective (Activation.restrictedLabel : Activation.State (Fin n)→_) ∧
    Function.Surjective (Activation.brokenLabel : Activation.State (Fin n)→_) ∧
    Fintype.card (Activation.F×Activation.F)=2^2 ∧
    Fintype.card (Activation.F×Activation.F×(Fin n→Activation.F))=2^(n+2) ∧
    (∀ (m : ℕ→Activation.F) (s : Activation.State (Fin n)) t,
      (Activation.weakRestrictedTraj m (s.c,s.a,s.b) t).1=
        (Activation.traj σ head (fun j=>Activation.restrictedAction (m j)) s t).c)

end Nightfall.GSP.Manuscript

namespace Nightfall.GSP.Manuscript
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation Nightfall.GSP.Fano

/-- Literal proposition frozen from GSPHammingEndpoint; separate from its proof. -/
def Frozen_hamming_converse_55 : Prop :=
  ∀ {M S : Type} [Fintype M] [DecidableEq M] [Fintype S]
    (n : ℕ) (hn : 0<n) (b : ℕ)
    (weight : S → ℝ) (hw : ∀ s,0≤weight s) (hw1 : ∑ s,weight s=1)
    (p : S → (Fin n → ZMod 2) × M → ℝ)
    (hp : ∀ s x,0≤p s x) (hp1 : ∀ s,∑ x,p s x=1)
    (hunif : ∀ s,sliceMass Prod.fst (p s)=uniform (Fin n → ZMod 2))
    (guess : S → Fin n → M → ZMod 2)
    (hcard : Fintype.card M≤2^b),
    let D := (∑ i : Fin n,∑ s,weight s*accessError (p s) (guess s) i)/(n:ℝ)
    (n:ℝ)*(Real.log 2-binaryEntropy D)≤(b:ℝ)*Real.log 2

end Nightfall.GSP.Manuscript

namespace Nightfall.GSP.Manuscript
open Nightfall.GSP.Examples

/-- Literal proposition frozen from GSPLiftEndpoint; separate from its proof. -/
def Frozen_lifted_cancellation_53 : Prop :=
  ∀ {K : Type} [Field K] [Fintype K]
    (k n d : ℕ) (hk : 1≤k) (hn : 1≤n) (hd : 2≤d),
    let J := Fin k
    let H := Fin (d-1)
    let V := Fin n→K
    let W := LocalLift H V
    let q := Fintype.card K
    Function.Bijective (liftCancel : CancelState J W→_) ∧
    (∀ s z : CancelState J W,
      (∀ t,(iterStep liftCancel s t).c.1=(iterStep liftCancel z t).c.1) ↔
        cancelLabel (publicState s)=cancelLabel (publicState z)) ∧
    Fintype.card W=q^(d*n) ∧
    (∀ (C A B : Type) [Fintype C] [Fintype A] [Fintype B]
      (Z : J→Type) [∀ j,Fintype (Z j)]
      (ec : W→C) (ea : W→A) (eb : W→B) (ex : (j : J)→W→Z j),
      LiftFeasible ec ea eb ex →
      q^((k+3)*n)≤Fintype.card C*Fintype.card A*Fintype.card B*∏ j,Fintype.card (Z j)) ∧
    LiftFeasible (Prod.fst : W→V) Prod.fst Prod.fst (fun _ : J=>Prod.fst)

end Nightfall.GSP.Manuscript

end
