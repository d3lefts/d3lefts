import CausalObservationTerminal

/-! Actual capped policy with re-selection after the first refused query.
No extra read is permitted after the cap. On non-aborting inputs the
reported target/estimate pairs agree with the uncapped execution.
The manuscript's final integrated risk bound additionally needs the
posterior-cylinder probability correspondence at each deadline. -/
namespace Nightfall.CausalObservation
open Finset
open Nightfall.Route1Polylog
open Nightfall.PaperVI
open Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence
open Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.Mixture
variable {ι α Θ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]

noncomputable def frozenSchedule (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → (ι → α) → ℝ) :
    ℕ → ℕ → PaidHistory ι α → Posterior ι α Θ → Schedule ι α
  | 0, _, _, _ => .done
  | h+1, k, H, s => .report s.target (mmean P s.weight s.target)
      (frozenSchedule P select h (k+1) H (selectPosterior select (k+1) H s))

/-- Until the first refused read, follow the uncapped schedule.
At the refused read keep the current target and posterior. Later
deadline targets are reselected from the actual capped history. -/
noncomputable def capSchedule (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → (ι → α) → ℝ) :
    Schedule ι α → ℕ → ℕ → ℕ → PaidHistory ι α →
      Posterior ι α Θ → Schedule ι α
  | .done, _, _, _, _, _ => .done
  | .report g y next, m, k, h, H, s =>
      .report g y (capSchedule P select next m (k+1) (h-1) H
        (selectPosterior select (k+1) H s))
  | .read j next, 0, k, h, H, s => frozenSchedule P select h k H s
  | .read j next, m+1, k, h, H, s =>
      .read j (fun b => capSchedule P select (next b) m k h
        (H ++ [(j,b)]) (child P s j b))

def reportValues : Schedule ι α → (ι → α) → List (ℝ × ℝ)
  | .done, _ => []
  | .report g y next, x => (g x,y) :: reportValues next x
  | .read j next, x => reportValues (next (x j)) x

theorem frozen_no_reads (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → (ι → α) → ℝ)
    (h k : ℕ) (H : PaidHistory ι α) (s : Posterior ι α Θ) (x : ι → α) :
    scheduleReads (frozenSchedule P select h k H s) x = 0 := by
  induction h generalizing k H s with
  | zero => rfl
  | succ h ih => exact ih (k+1) H (selectPosterior select (k+1) H s)

theorem frozen_legal (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → (ι → α) → ℝ)
    (R : ℕ → Finset ι) (h k : ℕ) (H : PaidHistory ι α) (s : Posterior ι α Θ) :
    scheduleLegal R k s.read (frozenSchedule P select h k H s) := by
  induction h generalizing k H s with
  | zero => trivial
  | succ h ih => exact ih (k+1) H (selectPosterior select (k+1) H s)

theorem capped_path_budget (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → (ι → α) → ℝ)
    (u : Schedule ι α) (m k h : ℕ) (H : PaidHistory ι α)
    (s : Posterior ι α Θ) (x : ι → α) :
    scheduleReads (capSchedule P select u m k h H s) x ≤ m := by
  induction u generalizing m k h H s with
  | done => simp [capSchedule,scheduleReads]
  | report g y next ih =>
      exact ih m (k+1) (h-1) H (selectPosterior select (k+1) H s)
  | read j next ih =>
      cases m with
      | zero => simp [capSchedule,frozen_no_reads]
      | succ m =>
          have hh := ih (x j) m k h (H ++ [(j,x j)]) (child P s j (x j))
          simp only [capSchedule,scheduleReads]
          omega

theorem capped_legal (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → (ι → α) → ℝ)
    (R : ℕ → Finset ι)
    (u : Schedule ι α) (m k h : ℕ) (H : PaidHistory ι α)
    (s : Posterior ι α Θ) (hu : scheduleLegal R k s.read u) :
    scheduleLegal R k s.read (capSchedule P select u m k h H s) := by
  induction u generalizing m k h H s with
  | done => trivial
  | report g y next ih =>
      exact ih m (k+1) (h-1) H (selectPosterior select (k+1) H s) hu
  | read j next ih =>
      cases m with
      | zero => exact frozen_legal P select R h k H s
      | succ m =>
          exact ⟨hu.1,hu.2.1,fun b =>
            ih b m k h (H ++ [(j,b)]) (child P s j b) (hu.2.2 b)⟩

/-- Pathwise agreement is on the same input, not conditional on future
nonabort. Hence it can be used in the manuscript's union bound. -/
theorem capped_noabort_reports (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → (ι → α) → ℝ)
    (u : Schedule ι α) (m k h : ℕ) (H : PaidHistory ι α)
    (s : Posterior ι α Θ) (x : ι → α) (hx : scheduleReads u x ≤ m) :
    reportValues (capSchedule P select u m k h H s) x = reportValues u x := by
  induction u generalizing m k h H s with
  | done => rfl
  | report g y next ih =>
      simp only [capSchedule,reportValues]
      rw [ih m (k+1) (h-1) H (selectPosterior select (k+1) H s) hx]
  | read j next ih =>
      cases m with
      | zero =>
          simp only [scheduleReads] at hx
          omega
      | succ m =>
          simp only [capSchedule,reportValues]
          apply ih (x j) m k h (H ++ [(j,x j)]) (child P s j (x j))
          simp only [scheduleReads] at hx
          omega

/-- Markov bound for the actual path read count, on any finite source law.
Weights are the source probabilities; there is no independence premise. -/
theorem capped_abort_mass (ν : (ι → α) → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (u : Schedule ι α) (m : ℕ) :
    (∑ x, ν x*(if m < scheduleReads u x then (1:ℝ) else 0)) ≤
      (∑ x, ν x*(scheduleReads u x : ℝ))/((m:ℝ)+1) := by
  classical
  rw [le_div_iff₀ (by positivity)]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  split_ifs with hh
  · have hc : ((m:ℝ)+1) ≤ (scheduleReads u x:ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hh
    simpa using mul_le_mul_of_nonneg_left hc (hν x)
  · simp
    positivity

#print axioms Nightfall.CausalObservation.frozen_no_reads
#print axioms Nightfall.CausalObservation.capped_path_budget
#print axioms Nightfall.CausalObservation.capped_legal
#print axioms Nightfall.CausalObservation.capped_noabort_reports
#print axioms Nightfall.CausalObservation.capped_abort_mass
end Nightfall.CausalObservation
