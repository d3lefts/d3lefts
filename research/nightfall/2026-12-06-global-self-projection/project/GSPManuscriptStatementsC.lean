import GSPProductKernel
import GSPFeedback

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information

noncomputable section

def ControlledLaw {I : Type} [Fintype I] [DecidableEq I]
    {S U O : I → Type} [∀ i,Fintype (S i)] [∀ i,DecidableEq (O i)]
    (K : Plant U → (i : I) → Plant S → S i → ℝ)
    (out : (i : I) → S i → O i) (x : Plant S) :
    List (Plant O × Plant U) → Plant O → ℝ :=
  fun w final => wordLaw (ProductKernel.joint K) (fun x i => out i (x i)) w final x

/-- Causal action choice at each node can depend on its entire available
history (and on a seed supplied as an argument). In a joint transcript,
this fixes the policy factor independently of the hidden plant state. -/
def causalWeight {A O : Type} (policy : List (O × A) → O → A → ℝ)
    (prefix : List (O × A)) : List (O × A) → ℝ
  | [] => 1
  | (o,a)::w => policy prefix o a * causalWeight policy (prefix ++ [(o,a)]) w

/-- This is the actual closed-policy transcript recursion, rather than
an assumption of equality of its output laws. -/
def causalLaw {A S O : Type} [Fintype S] [DecidableEq O]
    (K : A → S → S → ℝ) (out : S → O)
    (policy : List (O × A) → O → A → ℝ) :
    List (O × A) → List (O × A) → O → S → ℝ
  | _, [], final, x => if out x=final then 1 else 0
  | prefix, (o,a)::w, final, x =>
    if out x=o then policy prefix o a *
      ∑ y, K a x y * causalLaw K out policy (prefix ++ [(o,a)]) w final y
    else 0

/-- Controlled contextual alphabets, simultaneous attainment, local
record decoding, independent transition randomness, graph preservation,
and actual seeded causal transcript preservation (3.4 and 3.8). -/
def ControlledContext38 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (S U O : I → Type)
    [∀ i,Fintype (S i)] [∀ i,Nonempty (S i)] [∀ i,DecidableEq (S i)] [∀ i,DecidableEq (O i)]
    (K : Plant U → (i : I) → Plant S → S i → ℝ)
    (out : (i : I) → S i → O i) (N : I → I → Prop),
    (∀ a i x u, 0 ≤ K a i x u) →
    (∀ a i x, ∑ u,K a i x u=1) →
    (∀ i a a' x x', a i=a' i → (∀ j,N i j → x j=x' j) → K a i x=K a' i x') →
    let L := ControlledLaw K out
    let E := LawEq L
    let hE := law_equivalence L
    let Q := fun i => Class E hE i
    ∀ [∀ i,Fintype (Q i)] [∀ i,DecidableEq (Q i)],
    (∀ (Z : I → Type) [∀ i,Fintype (Z i)]
      (e : (i : I) → S i → Z i)
      (predict : Plant Z → List (Plant O × Plant U) → Plant O → ℝ),
      (∀ i,Function.Surjective (e i)) →
      (∀ x,predict (fun i => e i (x i)) = L x) →
      ∀ i,Fintype.card (Q i) ≤ Fintype.card (Z i)) ∧
    (∃ r : (i : I) → Q i → S i,
      let e := fun i => Quotient.mk (contextSetoid E hE i)
      let p := fun (z : Plant Q) i => out i (r i (z i))
      let T := ProductKernel.reduced K e r
      (∀ i z,e i (r i z)=z) ∧
      (∀ i x,out i (r i (e i x))=out i x) ∧
      (∀ a z z',0 ≤ T a z z') ∧ (∀ a z,∑ z',T a z z'=1) ∧
      (∀ a z z',T a z z'=∏ i,sliceMass (e i)
        (K a i (ProductKernel.representative r z)) (z' i)) ∧
      (∀ i a a' z z', a i=a' i → (∀ j,N i j → z j=z' j) →
        sliceMass (e i) (K a i (ProductKernel.representative r z)) =
        sliceMass (e i) (K a' i (ProductKernel.representative r z'))) ∧
      (∀ w final x,wordLaw T p w final (classMap E hE x)=L x w final) ∧
      (∀ (R : Type) [Fintype R] (mass : R → ℝ)
        (policy : R → List (Plant O × Plant U) → Plant O → Plant U → ℝ),
        (∀ seed,0 ≤ mass seed) → (∑ seed,mass seed=1) →
        ∀ w final x,
        (∑ seed,mass seed * causalLaw T p (policy seed) [] w final (classMap E hE x)) =
        ∑ seed,mass seed * causalLaw (ProductKernel.joint K)
          (fun x i => out i (x i)) (policy seed) [] w final x))

/-- Exact active quotient with the actual coarsest original strong
relation, central/local minima and simultaneous exact state update. -/
def ActiveCompleteness41 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → Type)
    (A O : Type) (step : A → Plant S → Plant S) (out : Plant S → O),
    let E := TraceEq (augmented step) out
    let hE := trace_equivalence (augmented step) out
    let R := ContextEq E
    let Q := fun i => Class E hE i
    let C := Quotient (⟨E,hE⟩ : Setoid (Plant S))
    ∀ [Fintype C] [∀ i,Fintype (Q i)],
    (∀ x y,E x y ↔ ProductRel R x y) ∧
    Strong step out R ∧
    (∀ P,Strong step out P → ∀ i u v,P i u v → R i u v) ∧
    Fintype.card C = ∏ i,Fintype.card (Q i) ∧
    (∀ (Z : Type) [Fintype Z] (e : Plant S → Z)
      (predict : Z → List (Sum A (I × Plant S)) → O),
      Function.Surjective e →
      (∀ x w,predict (e x) w=out (run (augmented step) w x)) →
      Fintype.card C ≤ Fintype.card Z) ∧
    (∀ (Z : I → Type) [∀ i,Fintype (Z i)] (e : (i : I) → S i → Z i)
      (predict : Plant Z → List (Sum A (I × Plant S)) → O),
      (∀ i,Function.Surjective (e i)) →
      (∀ x w,predict (fun i => e i (x i)) w=out (run (augmented step) w x)) →
      ∀ i,Fintype.card (Q i) ≤ Fintype.card (Z i)) ∧
    (∃ next : Sum A (I × Plant S) → Plant Q → Plant Q,
      ∃ read : Plant Q → O,
        (∀ a x,next a (classMap E hE x)=classMap E hE (augmented step a x)) ∧
        (∀ x,read (classMap E hE x)=out x))

/-- Same minimal plant for every controller, not just a chosen fixed
controller. The controller register is included unchanged in the
closed state. This gives the deterministic embedded realization. -/
def EmbeddedRealization81 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (S U O : I → Type)
    (step : Plant U → Plant S → Plant S) (out : (i : I) → S i → O i)
    (N : I → I → Prop),
    (∀ i a a' x y,a i=a' i → (∀ j,N i j → x j=y j) → step a x i=step a' y i) →
    let o := fun (x : Plant S) i => out i (x i)
    let E := TraceEq step o
    let hE := trace_equivalence step o
    let Q := fun i => Class E hE i
    ∀ [∀ i,Fintype (Q i)],
    (∃ rep : (i : I) → Q i → S i,
      let e := fun i => Quotient.mk (contextSetoid E hE i)
      let next := weakStep step e rep
      let read := weakOut o rep
      (∀ i z,e i (rep i z)=z) ∧
      (∀ i a a' z z',a i=a' i → (∀ j,N i j → z j=z' j) → next a z i=next a' z' i) ∧
      (∀ w x,read (run next w (classMap E hE x))=o (run step w x)) ∧
      (∀ (G : I → Type) (ctrl : (i : I) → G i → O i → U i × G i)
        (x : Plant S) (g : Plant G) (t : ℕ),
        let C := fun (v : Plant G) (z : Plant O) =>
          ((fun i => (ctrl i (v i) (z i)).1),(fun i => (ctrl i (v i) (z i)).2))
        Feedback.closedObs step o C (x,g) t =
        Feedback.closedObs next read C (classMap E hE x,g) t))

end
end Nightfall.GSP.Manuscript
