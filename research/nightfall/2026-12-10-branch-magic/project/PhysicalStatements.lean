import PSDStatements

namespace BranchMagic

open Matrix
open scoped ComplexOrder

/-- The physical partial trace over the complement of a coordinate
region. For a binary register, take X and Y to be the bit strings
on the region and its complement respectively. -/
def regionTrace {X Y : Type} [Fintype Y]
    (A : Matrix (X × Y) (X × Y) ℂ) : Matrix X X ℂ :=
  fun x z => ∑ y : Y, A (x,y) (z,y)

/-- Unphased local X^g Z^s expectations in the computational basis.
Global factors of i used in Hermitian Pauli conventions do not
affect equality of the expectations. -/
def regionPauli {X Y : Type} [AddCommGroup X] [Fintype X] [Fintype Y]
    (A : Matrix (X × Y) (X × Y) ℂ) (g : X) (s : AddChar X ℂ) : ℂ :=
  ∑ x : X, s x * (∑ y : Y, A (x,y) (x+g,y))

/-- Exact equality of physical reduced matrices is equivalent to
equality of all local Pauli expectations. No assumption about the
rank or purity of either competitor. This is the actual finite
tensor-coordinate Fourier adapter needed in Section 8 and Theorem
10.2, rather than a hypothesis that the Pauli data are complete. -/
def physicalPauliComplete : Prop :=
  ∀ (X Y : Type) [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype Y]
    (A B : Matrix (X × Y) (X × Y) ℂ),
    (∀ x : X, x+x=0) →
    (regionTrace A = regionTrace B ↔
      ∀ g s, regionPauli A g s = regionPauli B g s)

/-- Marginals of code-supported matrices have the compressed
Fourier formula, with the invisible codeword shifts simply zero.
A code embedding need not be linear for this statement. -/
def compressedPauli : Prop :=
  ∀ (X V : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
    [Fintype V] (c : V → X) (g : X) (s : AddChar X ℂ)
    (A : Matrix X X ℂ),
    Function.Injective c →
    (∀ x z, x ∉ Set.range c → A x z=0) →
    (∑ x : X, s x * A x (x+g)) =
      ∑ v : V, s (c v) * A (c v) (c v+g)

/-- Product of arbitrary block factors over a synchronized coset,
with the cost pigeonhole from the lower bound of Theorem 14.2.
Each marked block has zero local sum at cost a, and each block
has cost at least a. Below am + j, at least one marked block
must attain a. This theorem proves vanishing of the actual
product-domain sum, without assuming its factorization. -/
def syncVanishing : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I]
    (V : I → Type) [∀ i, Fintype (V i)]
    (M : Finset I) (cost : I → ℕ) (a : ℕ)
    (f : (t : Bool) → (i : I) → V i → ℂ),
    (∀ i, a ≤ cost i) →
    (∑ i, cost i) < a * Fintype.card I + M.card →
    (∀ t i, i ∈ M → cost i = a → (∑ x : V i, f t i x)=0) →
    (∀ t, (∑ x : (∀ i, V i), ∏ i, f t i (x i))=0)

end BranchMagic
