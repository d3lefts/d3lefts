import GETerminalTranscript
import GEInfoTree

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {X T : Type*} {I A : Type} [Fintype X] [Fintype T] [Fintype A] [DecidableEq A]

/-- Expected information gained at read depth k, with stopped histories
contributing zero. Bayes masses are multiplied along the actual read path. -/
def gainAtDepth (obs : I → X → A) :
    (n : ℕ) → (T → ℝ) → (T → X → ℝ) → ReadTree I A → ℝ
  | _,_,_,.stop _ => 0
  | 0,w,Q,.read i _ => generatorInfo w (observationRows (obs i) Q)
  | n+1,w,Q,.read i next =>
      ∑ a, sliceMass (obs i) (mixture w Q) a *
        gainAtDepth obs n (childWeight (obs i) w Q a) (childRow (obs i) Q a) (next a)

theorem depth_gains_eq_recursive_extraction (obs : I → X → A) :
    ∀ (n : ℕ) (w : T → ℝ) (Q : T → X → ℝ) (r : ReadTree I A), Fits n r →
      (∑ k ∈ range n, gainAtDepth obs k w Q r) = extractedInfo obs w Q r := by
  intro n
  induction n with
  | zero =>
    intro w Q r h
    cases r with
    | stop j => simp [extractedInfo]
    | read i next => exact False.elim h
  | succ n ih =>
    intro w Q r h
    cases r with
    | stop j =>
      have hs (k : ℕ) : gainAtDepth obs k w Q (.stop j) = 0 := by cases k <;> rfl
      simp [hs,extractedInfo]
    | read i next =>
      change ∀ a, Fits n (next a) at h
      rw [Finset.sum_range_succ']
      simp only [gainAtDepth,extractedInfo]
      have hn (a : A) := ih (childWeight (obs i) w Q a) (childRow (obs i) Q a)
        (next a) (h a)
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hn]
      <;> ring

theorem layerwise_adaptive_information_ledger (obs : I → X → A) (n : ℕ)
    (w : T → ℝ) (Q : T → X → ℝ) (r : ReadTree I A)
    (hw : ∀ t, 0 ≤ w t) (hQ : ∀ t x, 0 ≤ Q t x) (h : Fits n r) :
    generatorInfo w Q =
      (∑ k ∈ range n, gainAtDepth obs k w Q r) + residualInfo obs w Q r := by
  rw [depth_gains_eq_recursive_extraction obs n w Q r h]
  exact adaptive_information_ledger obs n w Q r hw hQ h

end
end Nightfall.GEv6
