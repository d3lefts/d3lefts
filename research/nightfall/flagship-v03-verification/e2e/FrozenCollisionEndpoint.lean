import CosetConsequences
import PowerCollisionDichotomy

open scoped NumberField BigOperators
open NumberField Module
open Nightfall.PoweredClosure

namespace Nightfall.Flagship

variable {K D J : Type} [Field K] [NumberField K] [DecidableEq K]
  [Fintype D] [DecidableEq D] [Fintype J]

/-- Exact coefficient coordinates come from the presentation's power basis.
    They are not extra hypotheses on the polynomial map. -/
noncomputable def coefficientCoordinates (pb : PowerBasis ℚ K) (P : J → MvPolynomial D K)
    (j : J) (i : systemTerms P) (d : Fin pb.dim) : ℚ :=
  pb.basis.repr (systemCoefficient P j i) d

theorem coefficientCoordinates_sound (pb : PowerBasis ℚ K) (P : J → MvPolynomial D K) :
    ∀ j i, systemCoefficient P j i =
      ∑ d : Fin pb.dim, (coefficientCoordinates pb P j i d : K) * pb.gen ^ d.val := by
  intro j i
  calc
    _ = ∑ d : Fin pb.dim, (pb.basis.repr (systemCoefficient P j i) d) • pb.basis d :=
      (pb.basis.sum_repr (systemCoefficient P j i)).symm
    _ = _ := by simp only [coefficientCoordinates, pb.basis_eq_pow, Algebra.smul_def] <;> rfl

/-- For arbitrary affine polynomial systems, exact periodicity on every
    point, with its support determined by the point itself. -/
theorem presented_affine_periodic
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (P : J → MvPolynomial D K) (x : D → K) (n m : ℕ)
    (hn : polynomialThreshold pb.dim c P (coefficientCoordinates pb P) ≤ n)
    (hm : polynomialThreshold pb.dim c P (coefficientCoordinates pb P) ≤ m)
    (hmod : n % NumberField.Units.torsionOrder K = m % NumberField.Units.torsionOrder K) :
    (∀ j, MvPolynomial.eval (fun i => x i ^ n) (P j) = 0) ↔
      (∀ j, MvPolynomial.eval (fun i => x i ^ m) (P j) = 0) := by
  simpa only [assemble_supportedUnits] using
    affine_polynomial_unpowered_periodic pb c hc P (coefficientCoordinates pb P)
      (coefficientCoordinates_sound pb P) (coordinateSupport x) (supportedUnits x) n m hn hm hmod

/-- Polynomial-level coupling of the frozen collision dichotomy to the
    explicit cutoff and the arbitrary-affine periodicity proof. -/
theorem polynomial_injectivity_dichotomy [Nonempty D]
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (P : J → MvPolynomial D K) :
    let C := polynomialCollisionSystem P
    let N := polynomialThreshold pb.dim c C (coefficientCoordinates pb C)
    let F : (D → K) → J → K := fun x j => MvPolynomial.eval x (P j)
    let q := NumberField.Units.torsionOrder K
    (∀ n, 0 < n → ∃ x y : D → K, x ≠ y ∧
      F (fun i => x i ^ n) = F (fun i => y i ^ n)) ∨
    (∀ n, 0 < n → N ≤ n →
      (Function.Injective (fun x : D → K => F (fun i => x i ^ n)) ↔ n.Coprime q)) := by
  dsimp only
  refine numberField_polynomial_collision_dichotomy P _ ?_
  intro n m hn hm hmod z
  exact presented_affine_periodic pb c hc (polynomialCollisionSystem P) z n m hn hm hmod

#print axioms coefficientCoordinates_sound
#print axioms presented_affine_periodic
#print axioms polynomial_injectivity_dichotomy

end Nightfall.Flagship
