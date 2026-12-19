import IntegerMatrixTransport
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Field.Basic

open scoped BigOperators
namespace Nightfall.FiniteClassification

def unitLaurent {I J K : Type*} [Fintype I] [Field K]
    (A : Matrix J I ℤ) (x : I → Kˣ) : J → Kˣ :=
  fun j => ∏ i : I, x i ^ A j i

theorem intMatrixAct_toMul {I J K : Type*} [Fintype I] [Field K]
    (A : Matrix J I ℤ) (x : I → Kˣ) (j : J) :
    (intMatrixAct A (fun i => Additive.ofMul (x i)) j).toMul = unitLaurent A x j := by
  simp [intMatrixAct,unitLaurent]

theorem coe_unitLaurent {I J K : Type*} [Fintype I] [Field K]
    (A : Matrix J I ℤ) (x : I → Kˣ) (j : J) :
    (unitLaurent A x j : K) = ∏ i : I, (x i : K) ^ A j i := by
  simp [unitLaurent,Units.val_zpow_eq_zpow_val]

private theorem unit_system_iff_additive {I J L K : Type*} [Fintype I] [Field K]
    (A : Matrix J I ℤ) (E : Matrix L I ℤ) (b : J → Kˣ) (c : L → Kˣ) :
    (∃ x : I → Kˣ, unitLaurent A x = b ∧ ∀ l, unitLaurent E x l ≠ c l) ↔
    (∃ x : I → Additive Kˣ, intMatrixAct A x = (fun j => Additive.ofMul (b j)) ∧
       ∀ l, intMatrixAct E x l ≠ Additive.ofMul (c l)) := by
  constructor
  · rintro ⟨x,hx,hEx⟩
    refine ⟨fun i => Additive.ofMul (x i),?_ ,?_⟩
    · funext j
      exact Additive.toMul.injective (by rw [intMatrixAct_toMul]; exact congrFun hx j)
    · intro l he
      apply hEx l
      have h := congrArg Additive.toMul he
      rwa [intMatrixAct_toMul] at h
  · rintro ⟨x,hx,hEx⟩
    let y : I → Kˣ := fun i => (x i).toMul
    have hy : (fun i => Additive.ofMul (y i)) = x := rfl
    refine ⟨y,?_ ,?_⟩
    · funext j
      rw [← intMatrixAct_toMul,hy,hx]
      rfl
    · intro l he
      apply hEx l
      apply Additive.toMul.injective
      rw [← hy,intMatrixAct_toMul]
      exact he

/-- Checked integer matrix identities give an exact transport theorem on
the nonzero field coordinates, for both equations and exclusions. -/
theorem unit_torus_matrix_transport_iff {I J L K : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field K]
    (A : Matrix J I ℤ) (E : Matrix L I ℤ) (b : J → Kˣ) (c : L → Kˣ)
    (U Ui : Matrix J J ℤ) (V Vi : Matrix I I ℤ)
    (hU : Ui*U = 1) (hV : V*Vi = 1) :
    (∃ x : I → Kˣ, unitLaurent A x = b ∧ ∀ l, unitLaurent E x l ≠ c l) ↔
    (∃ y : I → Kˣ, unitLaurent ((U*A)*V) y = unitLaurent U b ∧
       ∀ l, unitLaurent (E*V) y l ≠ c l) := by
  rw [unit_system_iff_additive,unit_system_iff_additive]
  have he : (fun j => Additive.ofMul (unitLaurent U b j)) =
      intMatrixAct U (fun j => Additive.ofMul (b j)) := by
    funext j
    exact Additive.toMul.injective (intMatrixAct_toMul U b j).symm
  rw [he]
  exact torus_matrix_transport_iff A E _ _ U Ui V Vi hU hV

#print axioms unit_torus_matrix_transport_iff
end Nightfall.FiniteClassification
