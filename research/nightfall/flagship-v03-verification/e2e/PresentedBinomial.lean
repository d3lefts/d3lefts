import PresentedGram
import ComputableCosetCatalogue

open scoped BigOperators Matrix
open Module
namespace Nightfall.FiniteClassification

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [DecidableEq K]

/-- One executable catalogue from a field presentation and the Laurent rows.
    No matrix or root-list certificate is supplied by the caller. -/
def presentedBinomialCatalogue {m n : ℕ} (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → Kˣ) : Finset (LaurentPiece K n) :=
  let B := (findDominatingBound pb.dim_pos c).val
  let M := rationalInverse (presentedGram c)
  let powers : Fin pb.dim → K := fun i => pb.gen ^ i.val
  let q := presentedTorsionCard powers B M
  producedCatalogue A b q (presentedRootTable powers B M)

theorem presentedBinomialCatalogue_exact {m n : ℕ} (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hθ : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K)*pb.gen^i.val = 0)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → Kˣ) (hb : ∀ i, IsOfFinOrder (b i))
    (x : Fin n → Kˣ) :
    unitLaurent A x = b ↔
      ∃ p ∈ presentedBinomialCatalogue pb c A b, (fun i => (x i : K)) ∈ p.points := by
  let B := (findDominatingBound pb.dim_pos c).val
  let M := rationalInverse (presentedGram c)
  let q := presentedTorsionCard pb.basis B M
  have hM := rationalInverse_presentedGram_certificate pb c hθ
  unfold presentedBinomialCatalogue
  have hp : (fun i : Fin pb.dim => pb.gen ^ i.val) = pb.basis :=
    funext (fun i => (pb.basis_eq_pow i).symm)
  simp only [hp]
  exact producedCatalogue_exact A b q
    (presentedTorsionCard_pos pb c hθ M hM)
    (fun i => (presentedTorsionCard_annihilates pb c hθ M hM _).mp (hb i))
    (presentedRootTable pb.basis B M)
    (fun Q hQ u => (presentedRootTable_complete pb c hθ M hM Q hQ u).mpr) x

#print axioms presentedBinomialCatalogue_exact
end Nightfall.FiniteClassification
