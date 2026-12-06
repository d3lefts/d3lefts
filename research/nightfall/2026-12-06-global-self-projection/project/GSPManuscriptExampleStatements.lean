import GSPExamples
import GSPAffineInformation

namespace Nightfall.GSP.Manuscript
open Nightfall.GSP.Examples
open scoped BigOperators

/-- Strong local state updates for the actual star, with arbitrary
finite labels. Each tick uses only the previous joint encoded tuple. -/
def StarStrong {J V C : Type} [Fintype J] [AddCommGroup V]
    {Z : J → Type} (ec : V → C) (ea : (j : J) → V → Z j) : Prop :=
  Function.Injective ec ∧
  ∀ s t : StarState J V,
    ec s.c=ec t.c → (∀ j,ea j (s.a j)=ea j (t.a j)) →
    ec (starStep s).c=ec (starStep t).c ∧
    ∀ j,ea j ((starStep s).a j)=ea j ((starStep t).a j)

/-- Exact operational alphabet minima for Theorem 5.1.
The minima are in cardinal units, so the bit costs are exactly their
base-two logarithms. All lower bounds apply to arbitrary label maps. -/
def StarMinima51 : Prop :=
  ∀ (k n : ℕ), 2≤k → Even k → 1≤n →
    let V := Fin n → ZMod 2
    let J := Fin k
    (∀ (s : StarState J V), starStep (starStep (starStep (starStep s)))=s) ∧
    Function.Bijective (starStep : StarState J V → StarState J V) ∧
    Function.Surjective (starLabel : StarState J V → V×V) ∧
    (∀ s t : StarState J V,
      (∀ r,(iterStep starStep s r).c=(iterStep starStep t r).c) ↔ starLabel s=starLabel t) ∧
    (∀ (T : Type) [Fintype T] (e : StarState J V → T) (pred : T → ℕ → V),
      (∀ s r,pred (e s) r=(iterStep starStep s r).c) →
      2^(2*n)≤Fintype.card T) ∧
    (∀ (s : StarState J V) r,
      (iterStep cancelLabelStep (starLabel s) r).1=(iterStep starStep s r).c) ∧
    (∀ (C : Type) [Fintype C] (Z : J → Type) [∀ j,Fintype (Z j)]
      (ec : V → C) (ea : (j : J) → V → Z j)
      (pred : C → ((j : J) → Z j) → ℕ → V),
      (∀ s r,pred (ec s.c) (fun j=>ea j (s.a j)) r=(iterStep starStep s r).c) →
      2^n≤Fintype.card C ∧ (∀ j,2^n≤Fintype.card (Z j)) ∧
      2^((k+1)*n)≤Fintype.card C*∏ j,Fintype.card (Z j)) ∧
    (∀ (C : Type) [Fintype C] (Z : J → Type) [∀ j,Fintype (Z j)]
      (ec : V → C) (ea : (j : J) → V → Z j), StarStrong ec ea →
      2^((k+1)*n)≤Fintype.card C*∏ j,Fintype.card (Z j)) ∧
    StarStrong (fun v : V=>v) (fun (_ : J) (v : V)=>v) ∧
    Fintype.card (V×V)=2^(2*n) ∧
    Fintype.card V * Fintype.card (J→V)=2^((k+1)*n)

/-- The operational cardinal minima of Theorem 5.2 for every finite
field and every positive number of hidden registers. -/
def CancelMinima52 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k n : ℕ), 1≤k → 1≤n →
    let V := Fin n → K
    let J := Fin k
    let q := Fintype.card K
    Function.Bijective (cancelStep : CancelState J V → CancelState J V) ∧
    Function.Surjective (cancelLabel : CancelState J V → V×V) ∧
    (∀ s t : CancelState J V,
      (∀ r,(iterStep cancelStep s r).c=(iterStep cancelStep t r).c) ↔ cancelLabel s=cancelLabel t) ∧
    (∀ (T : Type) [Fintype T] (e : CancelState J V → T) (pred : T → ℕ → V),
      (∀ s r,pred (e s) r=(iterStep cancelStep s r).c) →
      q^(2*n)≤Fintype.card T) ∧
    (∀ (s : CancelState J V) r,
      (iterStep cancelLabelStep (cancelLabel s) r).1=(iterStep cancelStep s r).c) ∧
    (∀ (C A B : Type) [Fintype C] [Fintype A] [Fintype B]
      (Z : J → Type) [∀ j,Fintype (Z j)]
      (ec : V→C) (ea : V→A) (eb : V→B) (ex : (j : J)→V→Z j)
      (pred : C→A→B→((j : J)→Z j)→ℕ→V),
      (∀ s r,pred (ec s.c) (ea s.a) (eb s.b) (fun j=>ex j (s.x j)) r=(iterStep cancelStep s r).c) →
      q^n≤Fintype.card C ∧ q^n≤Fintype.card A ∧ q^n≤Fintype.card B ∧
      q^(3*n)≤Fintype.card C*Fintype.card A*Fintype.card B*∏ j,Fintype.card (Z j)) ∧
    (∀ (s : CancelState J V) r,
      (iterStep cancelWeak (s.c,s.a,s.b) r).1=(iterStep cancelStep s r).c) ∧
    (∀ (C A B : Type) [Fintype C] [Fintype A] [Fintype B]
      (Z : J → Type) [∀ j,Fintype (Z j)]
      (ec : V→C) (ea : V→A) (eb : V→B) (ex : (j : J)→V→Z j),
      CancelFeasible ec ea eb ex →
      q^n≤Fintype.card C ∧ q^n≤Fintype.card A ∧ q^n≤Fintype.card B ∧
      (∀ j,q^n≤Fintype.card (Z j)) ∧
      q^((k+3)*n)≤Fintype.card C*Fintype.card A*Fintype.card B*∏ j,Fintype.card (Z j)) ∧
    CancelFeasible (fun v : V=>v) (fun v : V=>v) (fun v : V=>v) (fun (_ : J) (v : V)=>v) ∧
    Fintype.card (V×V)=q^(2*n) ∧ Fintype.card (V×V×V)=q^(3*n) ∧
    Fintype.card (V×V×V)*Fintype.card (J→V)=q^((k+3)*n)

end Nightfall.GSP.Manuscript
