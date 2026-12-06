import GSPManuscriptEndpointsB
import GSPManuscriptControlledEndpoints
import GSPActivationInterfaces
import GSPArms
import GSPNoisy

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.Predictive
open Nightfall.GSP.Information Nightfall.GSP.AffineInformation

/-- Controlled linear minima, information decomposition, and both
feedback realizations of Corollary 3.9, on the same network. -/
theorem controlled_linear_39
    {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
    [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
    {A : Type} (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X)
    [Fintype (predictRows C M →ₗ[K] K)] [DecidableEq (predictRows C M →ₗ[K] K)]
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)] :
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
          ((fun i=>rowEvalMap (localRows C M i) (x i)),g) t) := by
  classical
  have h31 := local_minimum_31 C M off
  have h36 := three_tier_memory_36 C M off
  have h37 := information_decomposition_37 C M off
  refine ⟨h31,h36,h37,?_⟩
  obtain ⟨rep,hr,hw⟩ := h36.2.2.2.2.2.2
  refine ⟨rep,hr,?_⟩
  intro G ctrl x g t
  exact Feedback.embedded_feedback _ _ _ _ ctrl x _ g (fun w=>(hw w x).symm) t

/-- The actual nonlinear three-register counterexample of Proposition
7.3: exact predictive and local alphabets, including the arbitrary
nonlinear encoder lower bound and the weighted arm Wyner value. -/
theorem nonlinear_memory_73 (n : ℕ) (hn : 1≤n) :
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
       Fano.binaryEntropy s/2) := by
  classical
  dsimp only
  let V := Fin n → ZMod 2
  have hV : Fintype.card V=2^n := by simp [V]
  refine ⟨Examples.nonlinear_two,Examples.nonlinear_predictive_iff,?_,?_,?_,?_⟩
  · intro C A B _ _ _ ec ea eb pred hp
    let v : V := fun _=>1
    have hv : v≠0 := by
      intro h
      have hh := congrFun h (⟨0,by omega⟩ : Fin n)
      change (1:ZMod 2)=0 at hh
      exact one_ne_zero hh
    obtain ⟨hc,ha,hb⟩ := Examples.nonlinear_local_necessary v hv ec ea eb pred hp
    refine ⟨hV ▸ Fintype.card_le_of_injective ec hc,
      hV ▸ Fintype.card_le_of_injective ea ha,?_⟩
    simpa using Fintype.card_le_of_injective eb hb
  · change Fintype.card (V×V)=_
    rw [Fintype.card_prod,hV,show 2*n=n+n by omega,pow_add]
  · change Fintype.card (V×V×ZMod 2)=_
    simp only [Fintype.card_prod,hV,ZMod.card]
    rw [show 2*n+1=n+(n+1) by omega,pow_add,pow_add,pow_one]
  · apply Arms.zero_product_arm_value
    · positivity
    · exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

/-- All three predictive interfaces of Proposition 8.2 on its actual
cyclic plant: exact trace classes and the reversible fixed-action maps. -/
theorem reversible_interfaces_82 (n : ℕ) (hn : 2≤n) :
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
        (Activation.traj σ head (fun j=>Activation.restrictedAction (m j)) s t).c) := by
  classical
  dsimp only
  have h : 0<n := by omega
  refine ⟨Activation.cyclic_step_bijective n h hn,Activation.restricted_trace_iff _ _,
    Activation.broken_trace_iff n h,Activation.full_trace_iff n h,?_,?_,?_,?_,
    Activation.weak_restricted_exact _ _⟩
  · intro p
    exact ⟨⟨p.1,p.2,0,fun _=>0⟩,by simp [Activation.restrictedLabel]⟩
  · intro p
    exact ⟨⟨p.1,p.2.1,0,p.2.2⟩,by simp [Activation.brokenLabel]⟩
  · decide
  · simp [Activation.F,pow_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] <;> ring

end Nightfall.GSP.Manuscript
