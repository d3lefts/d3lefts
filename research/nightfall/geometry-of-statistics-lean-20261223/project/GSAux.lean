import Mathlib

/-! Finite facts about `ZMod 2`, kept apart from the noncomputable instances of the model. -/

namespace Nightfall.GeometryOfStatistics

theorem z2_add_self : ∀ a : ZMod 2, a + a = 0 := by decide

theorem z2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem z2_one_ne : (1 : ZMod 2) ≠ 0 := by decide

theorem z2_eq_of_add : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

theorem z2_third : ∀ a b c : ZMod 2, a + b + c = 0 → c = a + b := by decide

theorem z2_univ (s : Finset (ZMod 2)) (h : ∀ a, a ∈ s) : s = {0, 1} := by
  ext a
  rcases z2_cases a with rfl | rfl <;> simp [h]

theorem z2_sum {M : Type*} [AddCommMonoid M] [I : Fintype (ZMod 2)] (f : ZMod 2 → M) :
    ∑ a, f a = f 0 + f 1 := by
  rw [z2_univ (@Finset.univ (ZMod 2) I) (fun a => Finset.mem_univ a),
    Finset.sum_pair z2_one_ne.symm]

end Nightfall.GeometryOfStatistics
