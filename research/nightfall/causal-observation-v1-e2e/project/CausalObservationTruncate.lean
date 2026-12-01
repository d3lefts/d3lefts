import CausalObservationGuardFloor

namespace Nightfall.CausalObservation
open Finset
open Nightfall.Route1Polylog
open Nightfall.PaperVI
open Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence
open Nightfall.ProductSpace.RowBound
open Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.Mixture

variable {ι α Θ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]

/-- A history is a genuine list of paid coordinate/value pairs; masking
substitutes those known values, and makes the posterior target a section. -/
def fillHistory : PaidHistory ι α → (ι → α) → (ι → α)
  | [], x => x
  | (j,b)::rest, x => Function.update (fillHistory rest x) j b

def historySection (H : PaidHistory ι α) (g : (ι → α) → ℝ) :
    (ι → α) → ℝ := fun x => g (fillHistory H x)

def consistentHistory (H : PaidHistory ι α) (x : ι → α) : Prop :=
  ∀ jb ∈ H, x jb.1 = jb.2

theorem fillHistory_consistent (H : PaidHistory ι α) (x : ι → α)
    (h : consistentHistory H x) : fillHistory H x = x := by
  induction H with
  | nil => rfl
  | cons jb rest ih =>
    rcases jb with ⟨j,b⟩
    have hr : consistentHistory rest x := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hj : x j = b := h (j,b) (by simp)
    simp [fillHistory,ih hr,← hj]

theorem section_agrees (H : PaidHistory ι α) (x : ι → α)
    (g : (ι → α) → ℝ) (h : consistentHistory H x) :
    historySection H g x = g x := by
  unfold historySection
  rw [fillHistory_consistent H x h]

/-- Deadline output along a path. Each report contains the actual selected
section value and the estimate; future controls see the same paid history
on paths on which capping does not abort. -/
def runReports : Schedule ι α → (ι → α) → List (ℝ × ℝ)
  | .done, _ => []
  | .report g c next, x => (g x,c)::runReports next x
  | .read j next, x => runReports (next (x j)) x

/-- After a cap abort, use the same target selection rules on the policy's
own (now frozen) paid history, and output posterior means at every remaining
deadline, including the one in which the abort occurs. -/
noncomputable def noReadReports (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ))
    (H : PaidHistory ι α) (v : Θ → ℝ) : ℕ → ℕ → Schedule ι α
  | _, 0 => .done
  | k, n+1 =>
    let g := historySection H (select k H)
    .report g (mmean P v g) (noReadReports P select H v (k+1) n)

theorem noRead_zero (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ))
    (H : PaidHistory ι α) (v : Θ → ℝ) (k n : ℕ) (x : ι → α) :
    scheduleReads (noReadReports P select H v k n) x = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => exact ih (k+1)

theorem noRead_legal (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ))
    (R : ℕ → Finset ι) (H : PaidHistory ι α) (v : Θ → ℝ)
    (B : Finset ι) (k n : ℕ) :
    scheduleLegal R k B (noReadReports P select H v k n) := by
  induction n generalizing k with
  | zero => trivial
  | succ n ih => exact ih (k+1)

/-- Cap implementation. At a report the public deadline advances but no
query budget is spent. A query consumes exactly one unit. The first
attempted query at zero remaining budget triggers the no-read suffix. -/
noncomputable def capSchedule (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ)) :
    Schedule ι α → ℕ → ℕ → ℕ → PaidHistory ι α → (Θ → ℝ) → Schedule ι α
  | .done, _, _, _, _, _ => .done
  | .report g c next, m, k, n, H, v =>
      .report g c (capSchedule P select next m (k+1) (n-1) H v)
  | .read j next, 0, k, n, H, v => noReadReports P select H v k n
  | .read j next, m+1, k, n, H, v =>
      .read j fun a => capSchedule P select (next a) m k n
        (H++[(j,a)]) (upd P v j a)

theorem cap_read_bound (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ))
    (tree : Schedule ι α) :
    ∀ m k n H v x,
      scheduleReads (capSchedule P select tree m k n H v) x ≤ m := by
  induction tree with
  | done => intros; simp [capSchedule,scheduleReads]
  | report g c next ih =>
    intro m k n H v x
    exact ih m (k+1) (n-1) H v x
  | read j next ih =>
    intro m k n H v x
    cases m with
    | zero => simp [capSchedule,noRead_zero]
    | succ m =>
      have h := ih (x j) m k n (H++[(j,x j)]) (upd P v j (x j)) x
      simp only [capSchedule,scheduleReads]
      omega

theorem cap_preserves_legal (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ))
    (R : ℕ → Finset ι) (tree : Schedule ι α) :
    ∀ m k n H v B, scheduleLegal R k B tree →
      scheduleLegal R k B (capSchedule P select tree m k n H v) := by
  induction tree with
  | done => intros; trivial
  | report g c next ih =>
    intro m k n H v B h
    exact ih m (k+1) (n-1) H v B h
  | read j next ih =>
    intro m k n H v B h
    cases m with
    | zero => exact noRead_legal P select R H v B k n
    | succ m =>
      exact ⟨h.1,h.2.1,fun a =>
        ih a m k n (H++[(j,a)]) (upd P v j a) (insert j B) (h.2.2 a)⟩

/-- Exact path coupling: if the uncapped schedule uses at most m paid
queries on x, no abort occurs and all deadline reports are identical. -/
theorem cap_off_abort (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ))
    (tree : Schedule ι α) :
    ∀ m k n H v x, scheduleReads tree x ≤ m →
      runReports (capSchedule P select tree m k n H v) x = runReports tree x := by
  induction tree with
  | done => intros; rfl
  | report g c next ih =>
    intro m k n H v x h
    simp only [capSchedule,runReports]
    rw [ih m (k+1) (n-1) H v x h]
  | read j next ih =>
    intro m k n H v x h
    cases m with
    | zero =>
      simp only [scheduleReads] at h
      omega
    | succ m =>
      simp only [scheduleReads] at h
      have hh : scheduleReads (next (x j)) x ≤ m := by omega
      exact ih (x j) m k n (H++[(j,x j)]) (upd P v j (x j)) x hh

theorem cap_depth_min (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ))
    (R : ℕ → Finset ι) (tree : Schedule ι α)
    (m n : ℕ) (v : Θ → ℝ) (ht : scheduleLegal R 0 ∅ tree) (x : ι → α) :
    scheduleReads (capSchedule P select tree m 0 n [] v) x ≤
      min m (Fintype.card ι) := by
  apply le_min
  · exact cap_read_bound P select tree m 0 n [] v x
  · have h := schedule_depth R 0 ∅ _
      (cap_preserves_legal P select R tree m 0 n [] v ∅ ht) x
    simpa using h

/-- Posterior mean reporting property of capped paths, independently
of their risk. Abort branches still use their own selected target. -/
def meanReports (P : Θ → ι → α → ℝ) :
    (Θ → ℝ) → Schedule ι α → Prop
  | _, .done => True
  | v, .report g c next => c=mmean P v g ∧ meanReports P v next
  | v, .read j next => ∀ a, meanReports P (upd P v j a) (next a)

theorem noRead_means (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ))
    (H : PaidHistory ι α) (v : Θ → ℝ) (k n : ℕ) :
    meanReports P v (noReadReports P select H v k n) := by
  induction n generalizing k with
  | zero => trivial
  | succ n ih => exact ⟨rfl,ih (k+1)⟩

theorem cap_preserves_means (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ))
    (tree : Schedule ι α) :
    ∀ m k n H v, meanReports P v tree →
      meanReports P v (capSchedule P select tree m k n H v) := by
  induction tree with
  | done => intros; trivial
  | report g c next ih =>
    intro m k n H v h
    exact ⟨h.1,ih m (k+1) (n-1) H v h.2⟩
  | read j next ih =>
    intro m k n H v h
    cases m with
    | zero => exact noRead_means P select H v k n
    | succ m => exact fun a =>
        ih a m k n (H++[(j,a)]) (upd P v j a) (h a)

end Nightfall.CausalObservation
