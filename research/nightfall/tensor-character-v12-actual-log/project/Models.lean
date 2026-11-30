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

namespace Nightfall.TensorCharacterV12.ActualLog
open Finset
open Nightfall.TensorCharacterV12.Wave5
abbrev F2 := ZMod 2
def Primitive {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (S : Finset I) : Prop :=
  ∀ C : Finset I, C ⊆ S → C.Nonempty → (∑ i ∈ C, f i) ≠ 0
noncomputable instance primitiveDecidable {I G : Type*} [DecidableEq I]
    [AddCommGroup G] (f : I → G) : DecidablePred (Primitive f) := Classical.decPred _
noncomputable def rowSpan {I P : Type*} (p : I → P → F2) (A : Finset I) :
    Submodule F2 (P → F2) := Submodule.span F2 (p '' (A : Set I))
noncomputable def ind {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (p : I → G) (S : Finset I) : ℚ := if Primitive p S then 1 else 0
noncomputable def mobiusQ {I : Type*} [DecidableEq I]
    (f : Finset I → ℚ) (S : Finset I) : ℚ :=
  ∑ T ∈ S.powerset, (-1 : ℚ)^(S.card - T.card) * f T
noncomputable def w {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (p : I → G) (S : Finset I) : ℚ := mobiusQ (ind p) S
end Nightfall.TensorCharacterV12.ActualLog
