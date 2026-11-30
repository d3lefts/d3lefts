import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic

namespace Nightfall.TensorCharacterV12.Wave5
open Finset

noncomputable def squareIndex {I : Type*} (S : Finset I) : I →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

noncomputable def gradedMonomial {I : Type*} (S : Finset I) (a : ℚ) :
    PowerSeries (MvPolynomial I ℚ) :=
  PowerSeries.monomial S.card (MvPolynomial.monomial (squareIndex S) a)

noncomputable def wSeries {I : Type*} (w : Finset I → ℚ) (S : Finset I) :
    PowerSeries (MvPolynomial I ℚ) :=
  ∑ U ∈ S.powerset, gradedMonomial U (w U)

def SquareHomogeneous {I : Type*} (F : PowerSeries (MvPolynomial I ℚ)) : Prop :=
  ∀ n S, n ≠ S.card →
    (PowerSeries.coeff n F).coeff (squareIndex S) = 0

noncomputable def squareCoeff {I : Type*} (F : PowerSeries (MvPolynomial I ℚ))
    (S : Finset I) : ℚ :=
  (PowerSeries.coeff S.card F).coeff (squareIndex S)

end Nightfall.TensorCharacterV12.Wave5
