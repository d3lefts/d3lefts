import Mathlib

/-! Finite facts about the `[7,3,4]` simplex code, letter by letter. -/

namespace Nightfall.GeometryOfStatistics

theorem simplex_weight : ∀ a b c : ZMod 2, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    ((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) + (if a + b ≠ 0 then 1 else 0) +
      (if c ≠ 0 then 1 else 0) + (if a + c ≠ 0 then 1 else 0) +
      (if b + c ≠ 0 then 1 else 0) + (if a + b + c ≠ 0 then 1 else 0) : ℕ) = 4 := by
  decide

theorem simplex_coset : ∀ a b c : ZMod 2,
    3 ≤ ((if 1 + a ≠ 0 then 1 else 0) + (if 1 + b ≠ 0 then 1 else 0) +
      (if 1 + (a + b) ≠ 0 then 1 else 0) + (if 1 + c ≠ 0 then 1 else 0) +
      (if 1 + (a + c) ≠ 0 then 1 else 0) + (if 1 + (b + c) ≠ 0 then 1 else 0) +
      (if 1 + (a + b + c) ≠ 0 then 1 else 0) : ℕ) := by
  decide

theorem simplex_coset_one :
    ((if (1 : ZMod 2) + 1 ≠ 0 then 1 else 0) + (if (1 : ZMod 2) + 0 ≠ 0 then 1 else 0) +
      (if (1 : ZMod 2) + (1 + 0) ≠ 0 then 1 else 0) + (if (1 : ZMod 2) + 0 ≠ 0 then 1 else 0) +
      (if (1 : ZMod 2) + (1 + 0) ≠ 0 then 1 else 0) +
      (if (1 : ZMod 2) + (0 + 0) ≠ 0 then 1 else 0) +
      (if (1 : ZMod 2) + (1 + 0 + 0) ≠ 0 then 1 else 0) : ℕ) = 3 := by
  decide

/-- The dual of the simplex code with the all-ones word added is the simplex code. -/
theorem simplex_self : ∀ a b c d e f g : ZMod 2, a + c + e + g = 0 → b + c + f + g = 0 →
    d + e + f + g = 0 → a + b + c + d + e + f + g = 0 →
    c = a + b ∧ e = a + d ∧ f = b + d ∧ g = a + b + d := by
  decide

/-- Orthogonality of the simplex code to itself and to the all-ones word. -/
theorem simplex_orth : ∀ a b d a' b' d' : ZMod 2,
    a * a' + b * b' + (a + b) * (a' + b') + d * d' + (a + d) * (a' + d') +
      (b + d) * (b' + d') + (a + b + d) * (a' + b' + d') = 0 := by
  decide

theorem simplex_ones : ∀ a b d : ZMod 2,
    a + b + (a + b) + d + (a + d) + (b + d) + (a + b + d) = 0 := by
  decide

theorem seven_ones : (1 + 1 + 1 + 1 + 1 + 1 + 1 : ZMod 2) = 1 := by
  decide

theorem gens : (1 : ZMod 2) = 1 + 0 ∧ (0 : ZMod 2) = 0 + 0 ∧ (1 : ZMod 2) = 0 + 1 ∧
    (1 : ZMod 2) = 1 + 0 + 0 ∧ (1 : ZMod 2) = 0 + 1 + 0 ∧ (1 : ZMod 2) = 0 + 0 + 1 := by
  decide

end Nightfall.GeometryOfStatistics
