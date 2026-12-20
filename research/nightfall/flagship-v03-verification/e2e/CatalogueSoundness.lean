import ExecutableSupport

open scoped BigOperators Matrix
open Nightfall.FiniteClassification
namespace Nightfall.FiniteClassification

variable {K : Type} [Field K] [DecidableEq K]

theorem diagonalCatalogue_phase_ne_zero {m n : ℕ}
    (b : Fin m → Kˣ) (q : ℕ) (roots : ℕ → Finset Kˣ)
    (c : DiagonalData m n) (p : LaurentPiece K n) (hp : p ∈ diagonalCatalogue b q roots c) :
    ∀ j, p.phase j ≠ 0 := by
  rcases c with ⟨r,k,z,er,ec,d,U,Ui,V,Vi⟩
  unfold diagonalCatalogue at hp
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hp
  intro j
  change (∏ i : Fin r, (((v i : Kˣ) ^ V (ec.val.2 j) (.inl i) : Kˣ) : K)) ≠ 0
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Units.ne_zero ((v i : Kˣ) ^ V (ec.val.2 j) (.inl i)))

theorem LaurentPiece.points_ne_zero {n : ℕ} (p : LaurentPiece K n)
    (hp : ∀ j, p.phase j ≠ 0) (x : Fin n → K) (hx : x ∈ p.points) (j : Fin n) :
    x j ≠ 0 := by
  obtain ⟨u,rfl⟩ := hx
  apply mul_ne_zero (hp j)
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Units.ne_zero _)

end Nightfall.FiniteClassification

namespace Nightfall.Flagship
open NumberField Module
variable {K J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype J]

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1500000 in
theorem executable_supported_phase_ne_zero {m d : ℕ}
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ) (a : J → Fin m → K)
    (α : Fin m → Fin d → ℕ) (S : Finset (Fin d))
    (p : LaurentPiece K S.card) (hp : p ∈ executableSupportedCatalogue pb c a α S) :
    ∀ j, p.phase j ≠ 0 := by
  unfold executableSupportedCatalogue executableTorusCatalogue unionLabelCatalogue at hp
  dsimp only at hp
  obtain ⟨L,_,hL⟩ := Finset.mem_biUnion.mp hp
  let R := survivingIndex α S
  let β := fun i j => α (indexOf R i) (indexOf S j)
  let A := labelExponentMatrix β L.1
  let b := fun i => presentedUnit pb c (L.2 i)
  let g := fun i : Fin pb.dim => pb.gen ^ i.val
  let B := (findDominatingBound pb.dim_pos c).val
  let M := rationalInverse (presentedGram c)
  let q := presentedTorsionCard g B M
  change p ∈ diagonalCatalogue b q (presentedRootTable g B M) (produceDiagonal A).val at hL
  exact diagonalCatalogue_phase_ne_zero b q _ _ p hL

#print axioms executable_supported_phase_ne_zero
end Nightfall.Flagship
