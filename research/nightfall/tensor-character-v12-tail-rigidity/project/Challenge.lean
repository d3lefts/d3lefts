import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Nightfall.TensorCharacterV12.TailRigidity
open Finset
set_option maxHeartbeats 10000000
theorem full_rank_tail_rigidity {B X Y K : Type*}
    [Fintype B] [Fintype X]
    (a : B → X → ZMod 2) (b : B → Y → ZMod 2)
    (t : B → K → ZMod 2) (M : X → Y → ZMod 2) (tau : K → ZMod 2)
    (htau : tau ≠ 0) (hb : ∀ i, b i ≠ 0) (ht : ∀ i, t i ≠ 0)
    (hcard : Fintype.card B ≤ 4)
    (hrank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (fun y : Y => fun x : X => M x y))) = 4)
    (hfactor : ∀ x y k, (∑ i, a i x * b i y * t i k) = M x y * tau k) :
    Fintype.card B = 4 ∧ LinearIndependent (ZMod 2) a ∧ ∀ i, t i = tau := by sorry

end Nightfall.TensorCharacterV12.TailRigidity
