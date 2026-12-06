import GSPProductKernel
import GSPScalarArchitecture

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GSP

/-- Theorem 4.1: active trace classes are exactly the product of the
original coarsest strong classes; the common class alphabets attain
both active central and local minima and preserve the strong state
trajectory. The lower bounds allow arbitrary deterministic encoders,
even with centralized continuation. -/
def Interventional41 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I]
    (S O : I → Type) [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (A : Type) (step : A → Plant S → Plant S) (out : (i : I) → S i → O i),
    let obs := fun x : Plant S => fun i => out i (x i)
    let stepA := augmented step
    let E := TraceEq stepA obs
    let hE := trace_equivalence stepA obs
    let R := ContextEq E
    let Z := fun i => Class E hE i
    let enc := classMap E hE
    (∀ x y, E x y ↔ enc x = enc y) ∧
    Strong step obs R ∧
    (∀ Q, Strong step obs Q → ∀ i u v, Q i u v → R i u v) ∧
    Nat.card (Quotient (⟨E,hE⟩ : Setoid (Plant S))) =
      ∏ i, Nat.card (Z i) ∧
    (∀ (T : Type) [Finite T] (e : Plant S → T)
      (predict : T → List (Sum A (I × Plant S)) → Plant O),
      (∀ x w, predict (e x) w = obs (run stepA w x)) →
      Nat.card (Quotient (⟨E,hE⟩ : Setoid (Plant S))) ≤ Nat.card T) ∧
    (∀ (T : I → Type) [∀ i, Finite (T i)] (e : (i : I) → S i → T i)
      (predict : Plant T → List (Sum A (I × Plant S)) → Plant O),
      (∀ x w, predict (fun i => e i (x i)) w = obs (run stepA w x)) →
      ∀ i, Nat.card (Z i) ≤ Nat.card (T i)) ∧
    (∀ (T : I → Type) [∀ i, Finite (T i)] (e : (i : I) → S i → T i),
      Strong step obs (fun i u v => e i u = e i v) →
      ∀ i, Nat.card (Z i) ≤ Nat.card (T i)) ∧
    (∃ (next : Sum A (I × Plant S) → Plant Z → Plant Z)
      (dec : (i : I) → Z i → O i),
      (∀ a x, next a (enc x) = enc (stepA a x)) ∧
      (∀ x i, dec i (enc x i) = out i (x i)) ∧
      (∀ w x i, dec i (run next w (enc x) i) = out i (run stepA w x i)))

/-- The invariant-subspace and exact rank clauses of Theorem 4.2.
The scalar space is defined from the original and scalar modes, not
from its proposed grouped decomposition. -/
def ScalarRank42 : Prop :=
  ∀ (K I G A B : Type) [Field K] [Fintype I] [Fintype G] [DecidableEq G]
    (C : Submodule K (I → K)) (M : A → (I → K) →ₗ[K] (I → K))
    (group : I → G) (lam : B → G → K),
    (∀ g h,g ≠ h → ∃ b,lam b g ≠ lam b h) →
    let W := Scalar.scalarSpace C M group lam
    W = Scalar.groupedSpace C M group ∧
    Module.finrank K W = ∑ g,Module.finrank K (Scalar.groupedPart group W g)

end Nightfall.GSP.Manuscript
