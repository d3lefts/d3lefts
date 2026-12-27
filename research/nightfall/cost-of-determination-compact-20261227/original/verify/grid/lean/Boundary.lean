import Std
/- Arithmetic and small decision consequences. The finite searches and
   their reductions are external. Natural numbers include zero. -/
namespace Nightfall
-- Given two receipts, all possible true values after one substitution
-- lie among the two entries. One of the three symbols is safe.
def avoid (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

theorem safeTrit (a b v : Fin 3) (h : a = v ∨ b = v) : avoid a b ≠ v := by
  unfold avoid
  split
  · omega
  · split <;> omega

-- No decoder operating on a single arbitrarily replaceable trit works.
theorem oneFails (f : Fin 3 → Fin 3) : ∃ v a : Fin 3, f a = v :=
  ⟨f 0, 0, rfl⟩

-- Threshold step in the interpolation theorem.
theorem nextWidth (p H T : Nat) (pos : 0 < H) (h : p*H + H > T) :
    min T (p*H) + H > T := by
  simp only [Nat.min_def]
  split <;> omega

-- Hit deficit after deleting one pair at entry.  a is the number
-- of earlier omissions and b the number of later additions.
theorem oddEntry (a b : Nat) (hits : 4373 + 5*a ≤ 2*b) :
    2187 + a ≤ b := by omega

theorem pathSaving (v : Nat) (nonempty : 0 < v) (cap : v ≤ 243) :
    8*v + (v-1) < 9*v ∧ 8*v + (v-1) < 12544 := by omega

theorem tierCases (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 1003520) :
    r = 1 ∨ (2 ≤ r ∧ r + 17 ≤ 1003520) ∨
    (10 ≤ r ∧ r < 1003520) ∨ r = 1003520 := by omega
end Nightfall
#print axioms Nightfall.safeTrit
#print axioms Nightfall.oneFails
#print axioms Nightfall.nextWidth
#print axioms Nightfall.oddEntry
#print axioms Nightfall.pathSaving
#print axioms Nightfall.tierCases
