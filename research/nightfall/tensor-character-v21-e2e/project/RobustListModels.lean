import RobustGeometryModels

namespace Nightfall.TensorCharacterV12.RobustList
open Finset
open Nightfall.TensorCharacterV12.RobustGeometry
noncomputable def codeList {I K A : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    (C : Finset (I → Bool)) (E : (K → A) → (I → Bool)) (R : (I → Bool) → (K → A))
    (H : Finset K) (m : K → A) (t : ℕ) : Finset (I → Bool) := by
  classical
  exact C.filter fun x => hd (E (R x)) x ≤ t ∧ ∀ j ∉ H, R x j = m j
end Nightfall.TensorCharacterV12.RobustList
