import Series
import LogAlgebra

namespace Nightfall.TensorCharacterV12.LogSupport
open Finset
open Nightfall.TensorCharacterV12.Wave5
set_option maxHeartbeats 10000000
noncomputable def prune {I : Type*} (A : Finset I) :
    MvPolynomial I ℚ →ₐ[ℚ] MvPolynomial I ℚ :=
  (MvPolynomial.rename (R := ℚ) (fun i : A => i.val)).comp
    (MvPolynomial.killCompl (R := ℚ) (f := fun i : A => i.val) Subtype.val_injective)

theorem constant_wSeries {I : Type*} [DecidableEq I]
    (w : Finset I → ℚ) (A : Finset I) (hw : w ∅ = 1) :
    PowerSeries.constantCoeff (wSeries w A) = 1 := by sorry

theorem map_logOf {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (g : R →+* S) (F : PowerSeries R)
    (hF : PowerSeries.constantCoeff F = 1) :
    PowerSeries.map g (PowerSeries.logOf F) =
      PowerSeries.logOf (PowerSeries.map g F) := by sorry

theorem prune_monomial {I : Type*} [DecidableEq I]
    (A U : Finset I) (hU : U ⊆ A) (c : ℚ) :
    prune A (MvPolynomial.monomial (squareIndex U) c) =
      MvPolynomial.monomial (squareIndex U) c := by sorry

theorem prune_wSeries {I : Type*} [DecidableEq I]
    (A : Finset I) (w : Finset I → ℚ) :
    PowerSeries.map (prune A).toRingHom (wSeries w A) = wSeries w A := by sorry

theorem prune_outside_coefficient {I : Type*} [DecidableEq I]
    (A U : Finset I) (i : I) (hi : i ∈ U) (hni : i ∉ A)
    (P : MvPolynomial I ℚ) :
    (prune A P).coeff (squareIndex U) = 0 := by sorry

theorem log_outside_coefficient {I : Type*} [DecidableEq I]
    (w : Finset I → ℚ) (A U : Finset I) (hw : w ∅ = 1)
    (i : I) (hi : i ∈ U) (hni : i ∉ A) :
    squareCoeff (PowerSeries.logOf (wSeries w A)) U = 0 := by sorry

theorem log_disconnected_zero {I : Type*} [DecidableEq I]
    (w : Finset I → ℚ) (A B : Finset I)
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B)
    (h0 : w ∅ = 1)
    (hw : ∀ U ⊆ A, ∀ V ⊆ B, w (U ∪ V) = w U*w V) :
    squareCoeff (PowerSeries.logOf (wSeries w (A ∪ B))) (A ∪ B) = 0 := by sorry

end Nightfall.TensorCharacterV12.LogSupport
