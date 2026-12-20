import GeometricCoverageEndpoint
import ExecutableTorsionOrder

open scoped BigOperators NumberField
open Module NumberField Nightfall.FiniteClassification Nightfall.PoweredClosure
namespace Nightfall.Flagship

variable {K J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype J]

/-- The manuscript's input, cutoff, exact affine classification, geometric
    catalogue equality, periodicity, support-preserving finite alphabet,
    powered closure and collision dichotomy from one number-field presentation.
    The exponent in the collision clause is computed for the collision system. -/
theorem frozen_flagship {d : ℕ}
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (P : J → MvPolynomial (Fin d) K) :
    ∃ (m : ℕ) (r : J → Fin m → Fin pb.dim → ℚ) (α : Fin m → Fin d → ℕ),
      let N := max (presentationThreshold pb c r)
        (polynomialThreshold pb.dim c P (coefficientCoordinates pb P))
      let q := (presentationRoots pb c).card
      let a := presentationCoefficient pb r
      let C := executableSupportedCatalogue pb c a α
      let Vn (n : ℕ) (x : Fin d → K) :=
        ∀ j, MvPolynomial.eval (fun i => x i ^ n) (P j) = 0
      let U (S : Finset (Fin d)) (x : S → Kˣ) := fun k => (x (indexOf S k) : K)
      let F (x : Fin d → K) := fun j => MvPolynomial.eval x (P j)
      let R := polynomialCollisionSystem P
      let Nc := polynomialThreshold pb.dim c R (coefficientCoordinates pb R)
      (∀ j, presentationPolynomial pb r α j = P j) ∧
      (∀ x n, N ≤ n → (Vn n x ↔
        ∃ t ∈ C (coordinateSupport x), U (coordinateSupport x) (fun k => supportedUnits x k ^ n) ∈ t.points)) ∧
      (∀ (S : Finset (Fin d)) (x : S → Kˣ),
        (∃ t ∈ C S, U S x ∈ t.points) ↔
          ∃ z : SplitCoset S K, (∀ i, q • z.phase i = 0) ∧
            (∀ (u : S → Kˣ) j,
              MvPolynomial.eval (affinePad S (param z.paramPhase z.paramExponent u)) (P j) = 0) ∧
            z.Holds (torusPoint x)) ∧
      (∀ x n m, N ≤ n → N ≤ m → n % q = m % q → (Vn n x ↔ Vn m x)) ∧
      (∀ (S : Finset (Fin d)) n, N ≤ n →
        ((∃ x : S → Kˣ, Vn n (assembleSupport S x)) ↔
          ∃ x : S → Kˣ, (∀ i, ((x i : K) ^ q = 1)) ∧ Vn n (assembleSupport S x))) ∧
      (∃ B : (S : Finset (Fin d)) → Finset (SplitCoset S K),
        ∀ n, N ≤ n → affineClosure (poweredPolynomialSolutions P n) =
          {z | ∃ (S : Finset (Fin d)) (k : SplitCoset S K), k ∈ B S ∧
            z ∈ affineClosure {b : Fin d → K |
              admissible q (n.gcd q) k.fixedPhase ∧
              ∃ u : S → Kˣ, affinePad S (param k.paramPhase k.paramExponent u) = b}}) ∧
      (0 < d → ((∀ n, 0 < n → ∃ x y : Fin d → K, x ≠ y ∧
        F (fun i => x i ^ n) = F (fun i => y i ^ n)) ∨
        (∀ n, 0 < n → Nc ≤ n →
          (Function.Injective (fun x : Fin d → K => F (fun i => x i ^ n)) ↔ n.Coprime q)))) := by
  obtain ⟨m,r,α,hP,hx⟩ := executable_arbitrary_affine pb c hc P
  refine ⟨m,r,α,?_⟩
  dsimp only
  refine ⟨hP,?_,?_,?_,?_,?_,?_⟩
  · intro x n hn
    exact hx x n ((le_max_left _ _).trans hn)
  · intro S x
    rw [presentationRoots_card pb c hc]
    simpa only [hP] using executable_catalogue_exact_torsion_locus pb c hc r α S x
  · intro x n m hn hm hmod
    rw [presentationRoots_card pb c hc] at hmod
    exact presented_affine_periodic pb c hc P x n m
      ((le_max_right _ _).trans hn) ((le_max_right _ _).trans hm) hmod
  · intro S n hn
    rw [presentationRoots_card pb c hc]
    exact affine_polynomial_finite_alphabet pb c hc P (coefficientCoordinates pb P)
      (coefficientCoordinates_sound pb P) S n ((le_max_right _ _).trans hn)
  · obtain ⟨B,hB⟩ := presented_affine_poweredClosure pb c hc P
    refine ⟨B,?_⟩
    intro n hn
    rw [presentationRoots_card pb c hc]
    exact hB n ((le_max_right _ _).trans hn)
  · intro hd
    letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    rw [presentationRoots_card pb c hc]
    exact polynomial_injectivity_dichotomy pb c hc P

#print axioms frozen_flagship
end Nightfall.Flagship
