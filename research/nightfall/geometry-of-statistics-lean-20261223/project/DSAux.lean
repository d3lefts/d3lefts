import Mathlib

namespace Nightfall.DistanceSaturation

theorem zmod2_eq_one (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  revert x
  decide

/-! Finite facts about the `[3,2,2]` even-weight code, letter by letter. -/

theorem even_weight : ∀ a b c : ZMod 2, a + b + c = 0 → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    ((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) +
      (if c ≠ 0 then 1 else 0) : ℕ) = 2 := by
  decide

theorem even_meet : ∀ a b c a' b' c' : ZMod 2, a + b + c = 0 → a' + b' + c' = 0 →
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → (a' ≠ 0 ∨ b' ≠ 0 ∨ c' ≠ 0) →
    (a ≠ 0 ∧ a' ≠ 0) ∨ (b ≠ 0 ∧ b' ≠ 0) ∨ (c ≠ 0 ∧ c' ≠ 0) := by
  decide

theorem even_dual_weight : ∀ a b c : ZMod 2, a + b = 0 → b + c = 0 →
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    ((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) +
      (if c ≠ 0 then 1 else 0) : ℕ) = 3 := by
  decide

theorem even_last : ∀ a b c : ZMod 2, a + b + c = 0 → c = a + b := by
  decide

theorem one_add_one_zmod2 : (1 + 1 : ZMod 2) = 0 := by
  decide

end Nightfall.DistanceSaturation
