import GESlowLeakActualInjectionLaw

namespace Nightfall.GEv6.InjectionLaw

open Finset

/-- Push-forward averaging, with literal uniform samples rather than a
law characterized only by an assumed moment identity. -/
theorem uniform_push_expectation {X T : Type} [DecidableEq X] [Fintype X] [Fintype T]
    (f : T → X) (g : X → ℝ) :
    ∑ x, uniformPush f x * g x = (∑ t, g (f t)) / (Fintype.card T : ℝ) := by
  classical
  unfold uniformPush
  simp_rw [div_mul_eq_mul_div,Finset.sum_mul]
  rw [← Finset.sum_div,Finset.sum_comm]
  congr 1
  apply sum_congr rfl
  intro t _
  calc
    _ = ∑ x, if f t=x then g x else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases h : f t=x <;> simp [h]
    _ = g (f t) := by
      rw [sum_eq_single (f t)]
      · simp
      · intro x _ hx
        simp [Ne.symm hx]
      · simp

/-- Actual sampling chooses the uniform key assignment and the uniform
relabeling permutation independently. -/
theorem key_relabel_expectation {I A : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (h : Fintype.card I ≤ Fintype.card A)
    (r : ℕ) (hr : 0 < r) (g : (I → A) → ℝ) :
    ∑ x, keyRelabelMass h r x * g x =
      (∑ k : I → Fin r, (∑ π : Equiv.Perm A, g (sourcedLabel h k π)) /
        (Fintype.card (Equiv.Perm A) : ℝ)) / (r : ℝ) ^ Fintype.card I := by
  classical
  simp only [keyRelabelMass,if_neg hr.ne']
  rw [uniform_push_expectation,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,← Finset.sum_div]
  rw [div_div, mul_comm ((r : ℝ) ^ Fintype.card I) (Fintype.card (Equiv.Perm A) : ℝ)]

end Nightfall.GEv6.InjectionLaw
