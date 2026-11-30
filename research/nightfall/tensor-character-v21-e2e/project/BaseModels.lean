import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

namespace Nightfall.TensorCharacterV12
open Finset

def Primitive {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (S : Finset I) : Prop :=
  ∀ C : Finset I, C ⊆ S → C.Nonempty → (∑ i ∈ C, f i) ≠ 0

def depthExp : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | n + 3 => n + 1 + depthExp n

def generalQueryExp (d : ℕ) : ℕ := 2*d - 2 + 2*depthExp d
def smallQueryExp (d : ℕ) : ℕ := d - 1 + 2*depthExp d

noncomputable def influence {I : Type*} [DecidableEq I]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (a : I) : ℝ :=
  ∑ S ∈ A.filter (fun S => a ∈ S), (g S)^2

noncomputable def rootInfluence {I : Type*} [DecidableEq I]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (a : I) : ℝ :=
  Real.sqrt (influence A g a)

noncomputable def selected {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (t : ℝ) : Finset I :=
  univ.filter (fun a => t ≤ rootInfluence A g a)

noncomputable def omitted {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (t : ℝ) : Finset (Finset I) :=
  A.filter (fun S => ¬ S ⊆ selected A g t)

noncomputable def fiber {A G : Type*} [DecidableEq G]
    (S : Finset A) (z : A → G) (b : A → ℝ) (v : G) : ℝ :=
  ∑ a ∈ S.filter (fun a => z a = v), b a
end Nightfall.TensorCharacterV12
