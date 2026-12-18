import Poincare11b.Main
import Poincare11b.LB3

namespace Tao11aAudit
open scoped BigOperators
abbrev Signs (n : ℕ) := Fin n → Bool
noncomputable def mean {n : ℕ} (f : Signs n → ℝ) : ℝ :=
  (∑ x : Signs n, f x) / ((Fintype.card (Signs n) : ℕ) : ℝ)
def flipCoord {n : ℕ} (x : Signs n) (j : Fin n) : Signs n :=
  fun k => if k = j then !(x k) else x k
noncomputable def grad {n : ℕ} (f : Signs n → ℝ) (x : Signs n) : ℝ :=
  Real.sqrt (∑ j : Fin n, |(f x - f (flipCoord x j)) / 2| ^ 2)
theorem mean_eq {n : ℕ} (f : Signs n → ℝ) : mean f = Poincare11a.avg f := by
  simp [mean, Poincare11a.avg, Fintype.card_fun]
theorem flip_eq {n : ℕ} (x : Signs n) (j : Fin n) :
    flipCoord x j = Poincare11a.flip j x := by
  funext k
  by_cases h : k = j
  · subst k
    simp [flipCoord, Poincare11a.flip]
  · simp [flipCoord, Poincare11a.flip, h]
theorem grad_eq {n : ℕ} (f : Signs n → ℝ) (x : Signs n) :
    grad f x = Poincare11a.gradNorm f x := by
  simp [grad, Poincare11a.gradNorm, Poincare11a.D, flip_eq, sq_abs]
theorem literal_table_upper (n : ℕ) (f : Signs n → ℝ) :
    mean (fun x => |f x - mean f|) ≤ Real.sqrt (Real.pi / 2) * mean (grad f) := by
  have hg : grad f = Poincare11a.gradNorm f := funext (grad_eq f)
  simpa only [mean_eq, hg] using Poincare11b.poincare_L1_sharp n f
#print axioms literal_table_upper
#print axioms Poincare11b.C11a_eq
end Tao11aAudit
