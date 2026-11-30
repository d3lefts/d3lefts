import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace Nightfall.TensorCharacterV12.Wave3

open Finset Polynomial

noncomputable def affine (u v : ℝ) : Polynomial ℝ :=
  C u + X * C (v-u)

noncomputable def blockPath {A B : Type*} (terms : Finset A)
    (active : A → Finset B) (c : A → ℝ) (u v : A → B → ℝ) :
    Polynomial ℝ :=
  ∑ a ∈ terms, C (c a) * ∏ b ∈ active a, affine (u a b) (v a b)

noncomputable def blockValue {A B X : Type*} (terms : Finset A)
    (active : A → Finset B) (c : A → ℝ) (f : A → B → X → ℝ) (z : B → X) : ℝ :=
  ∑ a ∈ terms, c a * ∏ b ∈ active a, f a b (z b)

noncomputable def mix {B X : Type*} [DecidableEq X]
    (T : B → X → ℝ) (x : B → X) (t : ℝ) (b : B) (y : X) : ℝ :=
  (1-t)*(if y = x b then 1 else 0) + t*T b y

noncomputable def avg {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x)/(Fintype.card X : ℝ)

end Nightfall.TensorCharacterV12.Wave3
