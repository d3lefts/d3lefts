import Mathlib.Data.Fintype.Pi
import DiagonalWitness
import Mathlib.Algebra.Polynomial.Roots

open scoped BigOperators
namespace Nightfall.FiniteClassification

/-- Actual finite filter. The coefficient field supplies exact operations,
decidable equality and a complete finite list of candidate roots. -/
def diagonalCandidates {I B J K : Type*} [Fintype I] [Fintype B] [Fintype J]
    [DecidableEq I] [DecidableEq K] [Field K]
    (T : Finset K) (d : I → ℕ) (ζ : I → K) (u ω : J → K)
    (A : J → I → ℤ) (E : J → B → ℤ) :
    Finset (I → T) :=
  Finset.univ.filter (fun y =>
    (∀ i, (y i : K)^d i = ζ i) ∧
      ∀ j, (∀ b, E j b = 0) → u j*(∏ i : I, (y i : K)^A j i) ≠ ω j)

theorem diagonalCandidates_nonempty_iff {I B J K : Type*}
    [Fintype I] [Fintype B] [Fintype J] [DecidableEq I] [DecidableEq K] [Field K] [CharZero K]
    (d : I → ℕ) (hd : ∀ i, 0 < d i) (q : ℕ) (hq : 0 < q)
    (ζ : I → K) (hζ : ∀ i, ζ i ^ q = 1)
    (u ω : J → K) (hu : ∀ j, u j ^ q = 1) (hw : ∀ j, ω j ^ q = 1)
    (A : J → I → ℤ) (E : J → B → ℤ)
    (T : Finset K) (hT : ∀ z : K, z ^ (q * ∏ i : I, d i) = 1 → z ∈ T) :
    (diagonalCandidates T d ζ u ω A E).Nonempty ↔
    ∃ y : I → K, ∃ x : B → K, (∀ i, y i ^ d i = ζ i) ∧ (∀ b, x b ≠ 0) ∧
      ∀ j, (u j * (∏ i : I, y i ^ A j i)) * (∏ b : B, x b ^ E j b) ≠ ω j := by
  rw [diagonal_torus_feasible_iff_finite_candidates d hd q hq ζ hζ u ω hu hw A E T hT]
  simp only [diagonalCandidates,Finset.Nonempty,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Candidate root lists always exist mathematically. This proof is
noncomputable and does not implement polynomial factoring in number fields. -/
theorem exists_complete_diagonal_root_list {K : Type*} [Field K] (Q : ℕ) (hQ : 0 < Q) :
    ∃ T : Finset K, ∀ x : K, x ∈ T ↔ x^Q = 1 := by
  classical
  refine ⟨Polynomial.nthRootsFinset Q (1:K),?_⟩
  intro x
  exact Polynomial.mem_nthRootsFinset hQ (1 : K)

#print axioms diagonalCandidates_nonempty_iff
#print axioms exists_complete_diagonal_root_list
end Nightfall.FiniteClassification
