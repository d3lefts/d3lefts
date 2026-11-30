import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Nightfall.TensorCharacterV12.Wave2
open Finset

noncomputable def mobius {I : Type*} [DecidableEq I]
    (f : Finset I → ℝ) (S : Finset I) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ)^(S.card - T.card) * f T

noncomputable def colorings {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (S : Finset I) (c : I → K) :
    Finset (I → K) :=
  Fintype.piFinset (fun i => if i ∈ S then {c i} else univ)

end Nightfall.TensorCharacterV12.Wave2
