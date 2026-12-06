import GEKeySiteBasis
import GEKeyGramProjector

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder Kronecker ComplexOrder
noncomputable section
variable {I J U V S T : Type*}
variable [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype S] [Fintype T]
variable [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]
variable [DecidableEq S] [DecidableEq T]

def operatorCross (ρ : Sq (I × J)) (A : U → Sq I) (B : V → Sq J) : Matrix U V ℂ :=
  fun i j => tracePair ρ (localLeft (J:=J) (A i)) (localRight (I:=I) (B j))

theorem site_cross_matrix_eq_product (ρ : Sq (I × J)) (n : ℕ)
    (A : U → Sq I) (B : V → Sq J) (X : S → Sq (Fin n → I)) (Y : T → Sq (Fin n → J)) :
    operatorCross (tensorCopies ρ (n+1))
      (fun i : U × S => localSiteProduct (A i.1) (X i.2))
      (fun j : V × T => localSiteProduct (B j.1) (Y j.2)) =
    operatorCross ρ A B ⊗ₖ operatorCross (tensorCopies ρ n) X Y := by
  apply Matrix.ext
  rintro ⟨i,s⟩ ⟨j,t⟩
  exact tensor_copies_site_cross ρ n (A i) (X s) (B j) (Y t)

/-- The actual cross Gram matrix of a leading copy and a tail has the same
uniform contraction cap. Its row and column labels are simple product
operators, which the site-basis theorems show span all collective operators. -/
theorem site_cross_gram_cap (ρ : Sq (I × J)) (n : ℕ)
    (A : U → Sq I) (B : V → Sq J) (X : S → Sq (Fin n → I)) (Y : T → Sq (Fin n → J))
    (j0 : V) (t0 : T) (c : ℝ) (hc : 0 ≤ c) (h1 : c ≤ 1)
    (h0 : (centeredGramBound (constantCoordProjector j0) c -
      (operatorCross ρ A B).conjTranspose * operatorCross ρ A B).PosSemidef)
    (hn : (centeredGramBound (constantCoordProjector t0) c -
      (operatorCross (tensorCopies ρ n) X Y).conjTranspose *
        operatorCross (tensorCopies ρ n) X Y).PosSemidef) :
    let C := operatorCross (tensorCopies ρ (n+1))
      (fun i : U × S => localSiteProduct (A i.1) (X i.2))
      (fun j : V × T => localSiteProduct (B j.1) (Y j.2))
    (centeredGramBound (constantCoordProjector (j0,t0)) c - C.conjTranspose * C).PosSemidef := by
  dsimp only
  rw [site_cross_matrix_eq_product, ← constant_projector_kronecker]
  exact centered_kronecker_gram_bound _ _ _ _ c hc h1
    (constant_coordinate_projector_compl j0) (constant_coordinate_projector_compl t0)
    h0 hn
end
end Nightfall.GEv6.FullRank
