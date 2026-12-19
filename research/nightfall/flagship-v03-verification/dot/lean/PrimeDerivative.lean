import ShiftedSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

open Complex ArithmeticFunction
open scoped ArithmeticFunction
namespace Nightfall.PrimeZeta

theorem hasSum_primeSeries_deriv (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => -(Complex.log (p.val : ℂ) * (p.val : ℂ)^(-s)))
      (deriv primeSeries s) := by
  let a : ℝ := (s.re + 1)/2
  let U : Set ℂ := {z | a < z.re}
  have ha : 1 < a := by dsimp [a]; linarith
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hsU : s ∈ U := by change a < s.re; dsimp [a]; linarith
  let F : Nat.Primes → ℂ → ℂ := fun p w => (p.val : ℂ)^(-w)
  have hu : Summable (fun p : Nat.Primes => (p.val : ℝ)^(-a)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -a < -1)).subtype _
  have he (p : Nat.Primes) : F p = fun w => exp (log (p.val : ℂ) * (-w)) := by
    funext w
    exact cpow_def_of_ne_zero (by exact_mod_cast p.property.ne_zero) _
  have hF (p : Nat.Primes) : DifferentiableOn ℂ (F p) U := by
    rw [he]
    fun_prop
  have hFn (p : Nat.Primes) (w : ℂ) (hw : w ∈ U) : ‖F p w‖ ≤ (p.val : ℝ)^(-a) := by
    change ‖(p.val : ℂ)^(-w)‖ ≤ _
    rw [norm_natCast_cpow_of_pos p.property.pos, neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_lt.le) (neg_le_neg hw.le)
  have h := Complex.hasSum_deriv_of_summable_norm hu hF hU hFn hsU
  have hh : (fun p : Nat.Primes => -(Complex.log (p.val : ℂ) * (p.val : ℂ)^(-s))) =
      fun p => deriv (F p) s := by
    funext p
    rw [he]
    have hD : HasDerivAt (fun w : ℂ => log (p.val : ℂ) * (-w))
        (-log (p.val : ℂ)) s := by
      simpa using (hasDerivAt_id s).neg.const_mul (log (p.val : ℂ))
    rw [hD.cexp.deriv, cpow_def_of_ne_zero (by exact_mod_cast p.property.ne_zero)]
    ring
  rw [hh]
  exact h

#print axioms hasSum_primeSeries_deriv
end Nightfall.PrimeZeta
