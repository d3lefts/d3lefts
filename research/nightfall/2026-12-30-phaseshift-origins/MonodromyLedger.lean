import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Nightfall.Origins

/-- Every finite unit-diagonal upper-triangular observation of integer data is uniquely
recoverable from uniform error strictly below 1/2. The observation can be nonlinear in
later coordinates; only the displayed exact tail-cancellation law is required. -/
theorem triangular_integer_unique (N : ℕ) (a b : ℕ → ℤ) (A B y : ℕ → ℝ)
    (hagree : ∀ i, N ≤ i → a i = b i)
    (htri : ∀ i, i < N → (∀ j, i < j → a j = b j) →
      A i - B i = (a i : ℝ) - (b i : ℝ))
    (ha : ∀ i, i < N → |A i - y i| < 1/2)
    (hb : ∀ i, i < N → |B i - y i| < 1/2) :
    ∀ i, a i = b i := by
  have hn : ∀ d : ℕ, ∀ i : ℕ, N - i = d → a i = b i := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hid
      by_cases hi : i < N
      · have ht : ∀ j, i < j → a j = b j := by
          intro j hj
          exact ih (N-j) (by omega) j rfl
        have h := htri i hi ht
        have h1 := abs_lt.mp (ha i hi)
        have h2 := abs_lt.mp (hb i hi)
        have hc1 : (-1 : ℝ) < (a i : ℝ) - (b i : ℝ) := by linarith
        have hc2 : (a i : ℝ) - (b i : ℝ) < 1 := by linarith
        have hd1 : (-1 : ℤ) < a i - b i := by exact_mod_cast hc1
        have hd2 : a i - b i < (1 : ℤ) := by exact_mod_cast hc2
        omega
      · exact hagree i (by omega)
  intro i
  exact hn (N-i) i rfl

/-- The open threshold is sharp even for a one-coordinate identity observation. -/
theorem half_threshold_sharp : ∃ (a b : ℤ) (y : ℝ), a ≠ b ∧
    |(a : ℝ) - y| ≤ 1/2 ∧ |(b : ℝ) - y| ≤ 1/2 := by
  refine ⟨0, 1, 1/2, by decide, ?_, ?_⟩ <;> norm_num

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta BigOperators

/-- The normalized divisor witness has exactly one observable nonzero coordinate. -/
theorem divisor_sum_impulse (n : ℕ) :
    (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) = (if n = 1 then 1 else 0) := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] using h

/-- A coordinate-selective witness forces the certificate to query every coordinate. -/
theorem every_probe_necessary {I : Type*} [DecidableEq I] (S : Finset I)
    (target : (I → ℤ) → ℤ)
    (hbase : target (fun _ => 0) = 0)
    (himp : ∀ r : I, target (fun j => if j = r then 1 else 0) = 1)
    (hdet : ∀ a b : I → ℤ, (∀ j ∈ S, a j = b j) → target a = target b) :
    ∀ r : I, r ∈ S := by
  intro r
  by_contra hr
  have h := hdet (fun _ => 0) (fun j => if j = r then 1 else 0) (by
    intro j hj
    have hne : j ≠ r := by intro h; subst j; exact hr hj
    simp [hne])
  rw [hbase, himp] at h
  omega

#print axioms divisor_sum_impulse
#print axioms every_probe_necessary
#print axioms triangular_integer_unique
#print axioms half_threshold_sharp
end Nightfall.Origins
