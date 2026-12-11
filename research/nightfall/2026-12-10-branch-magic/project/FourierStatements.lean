import Mathlib
import T2UniformParseval

namespace BranchMagic

open Finset

/-- Arbitrary complex-valued data on finite fibres, with the full binary
character family of the quotient. Theorem 10.4's Fourier step, and its
converse. No positivity or unit-phase assumption is necessary. -/
def quotientFourier : Prop :=
  ∀ (X Q : Type) [Fintype X] [DecidableEq X] [AddCommGroup Q]
    [Fintype Q] [DecidableEq Q] (q : X → Q) (f : X → ℂ),
    (∀ a : Q, a+a=0) →
    ((∀ s : AddChar Q ℂ, (∑ x, s (q x)*f x)=0) ↔
     (∀ a : Q, (∑ x ∈ Finset.univ.filter (fun x => q x=a), f x)=0))

/-- The exact forced-kernel Fourier criterion, Lemma 11.2: if the
quotient fibres are pairs x, v x, zero Fourier data is equivalent
to cancellation on every pair. The physical identification of the
quotient with the visible characters is a separate adapter. -/
def forcedPairFourier : Prop :=
  ∀ (X Q : Type) [Fintype X] [DecidableEq X] [AddCommGroup Q]
    [Fintype Q] [DecidableEq Q] (q : X → Q) (v : X → X) (f : X → ℂ),
    (∀ a : Q, a+a=0) →
    Function.Surjective q →
    (∀ x, v x ≠ x) →
    (∀ x z, q z = q x ↔ z = x ∨ z = v x) →
    ((∀ s : AddChar Q ℂ, (∑ x, s (q x)*f x)=0) ↔
      (∀ x, f x+f (v x)=0))

/-- The centered Parseval identity for real signed coset coefficients,
Lemma 17.1. This uses the complete finite dual, not sampled characters.
The correspondence of posterior affine fibres to this dual is separate. -/
def centeredParseval : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    (∀ x : G, x+x=0) → ∀ c : G → ℝ,
    (∑ s : AddChar G ℂ,
      (Nightfall.StructuralInformation.T2UniformParseval.polynomial Finset.univ c s - c 0)^2) =
    (Fintype.card G : ℝ) * ∑ x ∈ Finset.univ.erase 0, (c x)^2

end BranchMagic
