import Mathlib

/-! Section 7: positive support of a product component forces the cut label.
This proves the rectangle step, not yet the optimized Wyner infimum. -/
namespace Nightfall.GEv6
theorem product_component_common {A B K : Type*}
    (p : A → ℝ) (q : B → ℝ) (f : A → K) (g : B → K)
    (a₀ : A) (b₀ : B) (ha : 0 < p a₀) (hb : 0 < q b₀)
    (h : ∀ a b, 0 < p a * q b → f a = g b) :
    ∃ k, (∀ a, 0 < p a → f a = k) ∧
         (∀ b, 0 < q b → g b = k) := by
  refine ⟨g b₀, ?_, ?_⟩
  · intro a hpa
    exact h a b₀ (mul_pos hpa hb)
  · intro b hqb
    exact (h a₀ b (mul_pos ha hqb)).symm.trans (h a₀ b₀ (mul_pos ha hb))

open Finset Real
/-- The exact entropy chain for a joint law written as mass times normalized row.
No nonzero-probability assumption is necessary. -/
theorem component_entropy_chain {K X : Type*} [Fintype K] [Fintype X]
    (w : K → ℝ) (p : K → X → ℝ) (hp : ∀ k, ∑ x, p k x = 1) :
    (∑ k, ∑ x, negMulLog (w k * p k x)) =
      (∑ k, negMulLog (w k)) + ∑ k, w k * (∑ x, negMulLog (p k x)) := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Real.negMulLog_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp k, one_mul, ← Finset.mul_sum]

/-- For a finite ledger the cumulative gain is the initial potential minus
the terminal potential. The stochastic chain rule supplying the steps is separate. -/
theorem finite_ledger (J : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (J i - J (i+1))) = J 0 - J n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end Nightfall.GEv6
