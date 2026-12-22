import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Basic.Complex.Basic
import Nightfall.Phase

open scoped BigOperators
namespace Nightfall.Recoverability

/-- A finite bipartite wavefunction, with retained coordinate R and
    discarded coordinate E. A binary code embedding into physical words
    gives such a wavefunction after splitting a region from its complement. -/
abbrev Wave (R E : Type*) := R → E → ℂ

def crossMatrix {R E : Type*} [Fintype E] (u v : Wave R E) : Matrix R R ℂ :=
  fun r s => ∑ e, u r e * star (v s e)

def discardedMatrix {R E : Type*} [Fintype R] (u : Wave R E) : Matrix E E ℂ :=
  fun e f => ∑ r, u r e * star (u r f)

def waveMass {R E : Type*} [Fintype R] [Fintype E] (u : Wave R E) : ℝ :=
  ∑ r, ∑ e, Complex.normSq (u r e)

def normalized {R E : Type*} [Fintype R] [Fintype E] (u : Wave R E) : Prop :=
  waveMass u = 1

/-- Cross matrix extracted from any flat phase on an explicitly listed
    support. The definition sums matching discarded substrings only. -/
noncomputable def supportedWave {R E W : Type*} [Fintype W]
    [DecidableEq R] [DecidableEq E] (word : W → R × E) (amp : W → ℂ) : Wave R E :=
  fun r e => ∑ w, if word w = (r,e) then amp w else 0

theorem cross_rank_one {R E : Type*} [Fintype E]
    (a b : R → ℂ) (f g : E → ℂ) (r s : R) :
    crossMatrix (fun r e => a r * f e) (fun r e => b r * g e) r s =
      (a r * star (b s)) * ∑ e, f e * star (g e) := by
  unfold crossMatrix
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [star_mul]
  ring

theorem cross_zero_of_discarded_disjoint {R E : Type*} [Fintype E]
    (u v : Wave R E) (h : ∀ e, (∀ r, u r e = 0) ∨ (∀ s, v s e = 0)) :
    crossMatrix u v = 0 := by
  ext r s
  unfold crossMatrix
  apply Finset.sum_eq_zero
  intro e _
  rcases h e with he | he
  · simp [he]
  · simp [he]

theorem cross_conjugate {R E : Type*} [Fintype E] (u v : Wave R E) :
    (crossMatrix u v).conjTranspose = crossMatrix v u := by
  ext i j
  simp only [Matrix.conjTranspose_apply, crossMatrix, star_sum, star_mul, star_star]

theorem equal_discarded_of_retained_permutation {R E : Type*}
    [Fintype R] (u : Wave R E) (π : R ≃ R) :
    discardedMatrix (fun r e => u (π r) e) = discardedMatrix u := by
  ext e f
  exact Equiv.sum_comp π (fun r => u r e * star (u r f))

/-- This is a purely matrix-level criterion. Deriving physical optimal
    visibility from the nuclear norm, and its exact value on the supports,
    requires the channel and singular-value proof separately. -/
def noCross {R E : Type*} [Fintype E] (u v : Wave R E) : Prop :=
  crossMatrix u v = 0

def sameDiscarded {R E : Type*} [Fintype R] (u v : Wave R E) : Prop :=
  discardedMatrix u = discardedMatrix v

theorem noCross_iff_entries {R E : Type*} [Fintype E] (u v : Wave R E) :
    noCross u v ↔ ∀ r s, ∑ e, u r e * star (v s e) = 0 := by
  constructor
  · intro h r s
    exact congrFun (congrFun h r) s
  · intro h
    ext r s
    exact h r s

end Nightfall.Recoverability
