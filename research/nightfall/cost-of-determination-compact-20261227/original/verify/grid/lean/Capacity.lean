import Std
/- Edition 22. Integer capacities in Theorem 15.
   The semantic implications and existence of extremal experiments are in the text. -/
namespace Nightfall
theorem slots (h d t : Nat) (hh : 2 ≤ h) :
    h * (d - t) ≤ d ↔ d ≤ h * t / (h - 1) := by
  rw [Nat.le_div_iff_mul_le (show 0 < h - 1 by omega)]
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_comm d h]
  omega
theorem fewerWitnesses (h r d t : Nat) (hh : 2 ≤ h)
    (hr : r ≤ h) (b : d ≤ h * t / (h - 1)) : r * (d - t) ≤ d :=
  Nat.le_trans (Nat.mul_le_mul_right _ hr) ((slots h d t hh).mpr b)
theorem disjointSlots (h d t : Nat) (hh : 2 ≤ h)
    (b : d ≤ h * t / (h - 1)) :
    ∃ inject : (Fin h × Fin (d - t)) → Fin d, ∀ x y, inject x = inject y → x = y := by
  have cap := (slots h d t hh).mpr b
  let m := d - t
  have step : ∀ i j : Fin h, i.val < j.val → (i.val + 1) * m ≤ j.val * m :=
    fun i j l => Nat.mul_le_mul_right _ l
  have gap : ∀ (x : Fin h × Fin m), x.1.val * m + x.2.val < (x.1.val + 1) * m := by
    intro x
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left x.2.isLt _
  let inj : (Fin h × Fin m) → Fin d := fun x =>
    ⟨x.1.val*m + x.2.val, Nat.lt_of_lt_of_le (gap x)
        (Nat.le_trans (Nat.mul_le_mul_right m x.1.isLt) cap)⟩
  refine ⟨inj,?_⟩
  intro x y e
  have u : x.1.val*m+x.2.val = y.1.val*m+y.2.val := congrArg Fin.val e
  have eq : x.1 = y.1 := by
    apply Fin.ext
    have u1 := gap x
    have u2 := gap y
    by_cases h1 : x.1.val < y.1.val
    · have le := step _ _ h1
      omega
    by_cases h2 : y.1.val < x.1.val
    · have le := step _ _ h2
      omega
    omega
  rw [eq] at u
  exact Prod.ext eq (Fin.ext (Nat.add_left_cancel u))
end Nightfall
#print axioms Nightfall.slots
#print axioms Nightfall.fewerWitnesses
#print axioms Nightfall.disjointSlots

