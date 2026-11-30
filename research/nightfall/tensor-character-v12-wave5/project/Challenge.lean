import Models

namespace Nightfall.TensorCharacterV12.Wave5
open Finset
set_option maxHeartbeats 10000000
theorem squareIndex_apply {I : Type*} [DecidableEq I] (S : Finset I) (i : I) :
    squareIndex S i = if i ∈ S then 1 else 0 := by sorry

theorem squareIndex_injective {I : Type*} [DecidableEq I] :
    Function.Injective (squareIndex (I := I)) := by sorry

theorem squareIndex_union {I : Type*} [DecidableEq I] (S T : Finset I)
    (hd : Disjoint S T) :
    squareIndex (S ∪ T) = squareIndex S + squareIndex T := by sorry

theorem squareIndex_sdiff {I : Type*} [DecidableEq I] (S U : Finset I)
    (h : U ⊆ S) :
    squareIndex U + squareIndex (S \ U) = squareIndex S := by sorry

theorem squareIndex_decompose {I : Type*} [DecidableEq I] (S : Finset I)
    (m n : I →₀ ℕ) (h : m+n = squareIndex S) :
    m.support ⊆ S ∧ m = squareIndex m.support ∧
      n = squareIndex (S \ m.support) := by sorry

theorem coeff_mul_squarefree {I : Type*} [DecidableEq I]
    (P Q : MvPolynomial I ℚ) (S : Finset I) :
    (P*Q).coeff (squareIndex S) =
      ∑ U ∈ S.powerset, P.coeff (squareIndex U) * Q.coeff (squareIndex (S \ U)) := by sorry

theorem gradedMonomial_mul {I : Type*} [DecidableEq I] (S T : Finset I)
    (a b : ℚ) (hd : Disjoint S T) :
    gradedMonomial S a * gradedMonomial T b = gradedMonomial (S ∪ T) (a*b) := by sorry

theorem wSeries_squareCoeff {I : Type*} [DecidableEq I]
    (w : Finset I → ℚ) (S U : Finset I) (h : U ⊆ S) :
    squareCoeff (wSeries w S) U = w U := by sorry

theorem wSeries_homogeneous {I : Type*} [DecidableEq I]
    (w : Finset I → ℚ) (S : Finset I) :
    SquareHomogeneous (wSeries w S) := by sorry

theorem graded_product_squareCoeff {I : Type*} [DecidableEq I]
    (F G : PowerSeries (MvPolynomial I ℚ))
    (hF : SquareHomogeneous F) (hG : SquareHomogeneous G) (S : Finset I) :
    squareCoeff (F*G) S =
      ∑ U ∈ S.powerset, squareCoeff F U * squareCoeff G (S \ U) := by sorry

theorem squareHomogeneous_mul {I : Type*} [DecidableEq I]
    (F G : PowerSeries (MvPolynomial I ℚ))
    (hF : SquareHomogeneous F) (hG : SquareHomogeneous G) :
    SquareHomogeneous (F*G) := by sorry

theorem wSeries_factor {I : Type*} [DecidableEq I]
    (w : Finset I → ℚ) (A B : Finset I) (hd : Disjoint A B)
    (hw : ∀ U ⊆ A, ∀ V ⊆ B, w (U ∪ V) = w U*w V) :
    wSeries w (A ∪ B) = wSeries w A * wSeries w B := by sorry

end Nightfall.TensorCharacterV12.Wave5
