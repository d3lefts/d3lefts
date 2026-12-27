import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The finite decoder over the reals. t specifies the gradient planes, w
the nonzero relation weights. x and y are the two signals per pair and b
is unrestricted. The response equation and existence of a spanning lift
of test jets are proved in the paper. -/
namespace ClockPairs
open Finset

theorem response (x y j m h r z : ℝ) (hr : r = 1) (hj : j = 0) (hm : m = 0) :
    r * (j*z + h * (r*y-m*x)) = h*y := by
  rw [hr,hj,hm]; ring

theorem parent (c p u f g : ℝ) (hf : f ≠ 0) :
    f^2*(c*(1/f)^2+2*(g/f)*(-p-2*u*(g/f)))=c-2*g*(p*f+2*u*g) := by
  field_simp
  ring

variable {I : Type*} [Fintype I]

theorem weighted_unique (t w x y : I → ℝ)
    (ht : Function.Injective t) (hw : ∀ i, w i ≠ 0)
    (sx : ∑ i, w i * x i = 0)
    (sy : ∑ i, w i * (t i*x i - y i) = 0)
    (a b c : ℝ) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (z : I → ℝ)
    (p : ∀ i, t i ^ 2 * x i - t i * y i + a * z i = 0)
    (q : ∀ i, y i + b * z i = 0)
    (r : ∀ i, -x i + c * z i = 0) :
    ∀ i, x i = 0 ∧ y i = 0 := by
  classical
  have root (i : I) : (a + b*t i + c*t i^2)*z i = 0 := by
    linear_combination p i + t i * q i + (t i)^2 * r i
  have double (i : I) (hi : z i ≠ 0) : b + 2*c*t i = 0 := by
    have eq := (mul_eq_zero.mp (root i)).resolve_right hi
    have off (k : I) (hne : k ≠ i) :
        w k * (t k * x k - y k) + t i * (w k * x k) = 0 := by
      have e : (t k-t i)*(w k*(t k*x k-y k)+t i*(w k*x k)) = 0 := by
        linear_combination w k * root k - w k * z k * eq -
          w k * (t k-t i) * q k - w k * (t k-t i)*(t k+t i)*r k
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (fun h => hne (ht h)))
    have s : ∑ k, (w k*(t k*x k-y k)+t i*(w k*x k)) = 0 := by
      rw [sum_add_distrib, ← mul_sum, sy, sx, mul_zero, add_zero]
    rw [sum_eq_single i (fun k _ h => off k h) (fun h => (h (mem_univ i)).elim)] at s
    have e : w i * z i * (b+2*c*t i) = 0 := by
      linear_combination s + w i * q i + 2*w i*t i * r i
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (hw i) hi)
  intro i
  by_cases hi : z i = 0
  · exact ⟨by simpa [hi] using r i, by simpa [hi] using q i⟩
  have d := double i hi
  have hc : c ≠ 0 := by
    intro h
    have hb : b = 0 := by simpa [h] using d
    have ha := (mul_eq_zero.mp (root i)).resolve_right hi
    simp [h,hb] at ha
    exact hn.elim (fun n => n ha) (fun o => o.elim (fun n => n hb) (fun n => n h))
  have off (k : I) (hne : k ≠ i) : w k*x k = 0 := by
    have hk : z k = 0 := by
      by_contra h
      have e : c*(t k - t i) = 0 := by
        linear_combination (double k h - d)/2
      exact hne (ht (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hc)))
    rw [show x k = 0 by simpa [hk] using r k, mul_zero]
  rw [sum_eq_single i (fun k _ h => off k h) (fun h => (h (mem_univ i)).elim)] at sx
  have hxi := (mul_eq_zero.mp sx).resolve_left (hw i)
  exact ((mul_ne_zero hc hi) (by linarith [r i])).elim

#print axioms response
#print axioms parent
#print axioms weighted_unique
end ClockPairs
