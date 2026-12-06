import GSPCore

namespace Nightfall.GSP

/-- Contextual equivalence implies full equivalence by replacing finitely
many coordinates, one at a time. Supporting lemma for 3.4, 3.8 and 4.1. -/
def ContextProductClaim : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → Type)
    (E : Plant S → Plant S → Prop), Equivalence E →
    ∀ x y : Plant S,
      ProductRel (ContextEq E) x y → E x y

/-- Relational part of Theorem 4.1: augmented trace equivalence factors
locally; its factors form the greatest strong record-preserving relation
for the original modes. Cardinality/realization consequences are separate. -/
def ActivationRelationClaim : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → Type)
    (A O : Type) (step : A → Plant S → Plant S) (out : Plant S → O),
      let E := TraceEq (augmented step) out
      let R := ContextEq E
      (∀ x y, E x y ↔ ProductRel R x y) ∧
      Strong step out R ∧
      (∀ Q, Strong step out Q →
        ∀ i u v, Q i u v → R i u v)

end Nightfall.GSP
