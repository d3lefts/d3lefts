import Models

namespace Nightfall.TensorCharacterV12.Selector
open Finset
open Nightfall.TensorCharacterV12.Wave6
set_option maxHeartbeats 10000000
def flip {I : Type*} [DecidableEq I] (x : I → Bool) (i : I) : I → Bool :=
  fun j => if j = i then !x j else x j

def monomial {I : Type*} (x : I → Bool) (S : Finset I) : ℝ :=
  ∏ j ∈ S, sign (x j)

noncomputable def selector {I : Type*} [DecidableEq I]
    (U : Finset I) (p : Coeff I) : Coeff I :=
  fun S => if U ⊆ S then p S else 0

theorem monomial_flip {I : Type*} [DecidableEq I]
    (x : I → Bool) (i : I) (S : Finset I) :
    monomial (flip x i) S = if i ∈ S then -monomial x S else monomial x S := by sorry

theorem selector_single_eval {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (p : Coeff I) (x : I → Bool) :
    ambientEval x (selector {i} p) =
      (ambientEval x p - ambientEval (flip x i) p)/2 := by sorry

theorem selector_single_bound {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (p : Coeff I) (M : ℝ) (hp : Bounded p M) :
    Bounded (selector {i} p) M := by sorry

theorem selector_insert {I : Type*} [DecidableEq I]
    (i : I) (U : Finset I) (p : Coeff I) :
    selector (insert i U) p = selector {i} (selector U p) := by sorry

theorem selector_bound {I : Type*} [Fintype I] [DecidableEq I]
    (U : Finset I) (p : Coeff I) (M : ℝ) (hp : Bounded p M) :
    Bounded (selector U p) M := by sorry

theorem monomial_abs {I : Type*} [DecidableEq I]
    (x : I → Bool) (S : Finset I) : |monomial x S| = 1 := by sorry

theorem deletion_ambient_eval {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → Bool) (U C : Finset I) (p : Coeff I) :
    ambientEval x (deletion U C p) =
      ∑ V : Finset I, if U ⊆ V then p V * monomial x (V \ C) else 0 := by sorry

theorem deletion_selector_identity {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → Bool) (U C : Finset I) (hCU : C ⊆ U) (p : Coeff I) :
    ambientEval x (deletion U C p) * monomial x C = ambientEval x (selector U p) := by sorry

theorem deletion_bound {I : Type*} [Fintype I] [DecidableEq I]
    (U C : Finset I) (hCU : C ⊆ U) (p : Coeff I) (M : ℝ)
    (hp : Bounded p M) : Bounded (deletion U C p) M := by sorry

end Nightfall.TensorCharacterV12.Selector
