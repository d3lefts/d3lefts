import Mathlib
namespace Nightfall.TensorCharacterV12.RobustGeometry
open Finset
def hd {I : Type*} [Fintype I] [DecidableEq I] (x y : I → Bool) : ℕ :=
  (univ.filter fun i => x i ≠ y i).card
def incidence {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    (L : I → Finset K) (j : K) : Finset I :=
  univ.filter fun i => j ∈ L i
noncomputable def rectangle {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K]
    [DecidableEq A] (R : K → Finset A) : Finset (K → A) := by
  classical
  exact univ.filter fun x => ∀ i, x i ∈ R i
def Isolated {K A : Type*} (U : Finset (K → A)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ i : K, (∀ j, j ≠ i → x j = y j) → x = y
end Nightfall.TensorCharacterV12.RobustGeometry
