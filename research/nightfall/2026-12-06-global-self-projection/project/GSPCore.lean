import Mathlib

namespace Nightfall.GSP

abbrev Plant {I : Type} (S : I → Type) := (i : I) → S i

def run {A X : Type} (step : A → X → X) : List A → X → X
  | [], x => x
  | a :: w, x => run step w (step a x)

def TraceEq {A X O : Type} (step : A → X → X) (out : X → O)
    (x y : X) : Prop :=
  ∀ w : List A, out (run step w x) = out (run step w y)

def ContextEq {I : Type} [DecidableEq I] {S : I → Type}
    (E : Plant S → Plant S → Prop) (i : I) (u v : S i) : Prop :=
  ∀ b : Plant S, E (Function.update b i u) (Function.update b i v)

def ProductRel {I : Type} {S : I → Type}
    (R : (i : I) → S i → S i → Prop) (x y : Plant S) : Prop :=
  ∀ i, R i (x i) (y i)

def Strong {I A O : Type} {S : I → Type}
    (step : A → Plant S → Plant S) (out : Plant S → O)
    (R : (i : I) → S i → S i → Prop) : Prop :=
  (∀ i, Equivalence (R i)) ∧
  (∀ x y, ProductRel R x y → out x = out y) ∧
  (∀ a x y, ProductRel R x y → ProductRel R (step a x) (step a y))

def augmented {I A : Type} [DecidableEq I] {S : I → Type}
    (step : A → Plant S → Plant S) :
    Sum A (I × Plant S) → Plant S → Plant S
  | .inl a, x => step a x
  | .inr (i, b), x => Function.update b i (x i)

end Nightfall.GSP
