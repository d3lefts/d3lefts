import CausalObservationComposition

/-! Finite-horizon assembly of actual history-selected source trees.
Stage existence is an explicit input here; this module does not assume a
global schedule budget, or infer the exact degree constants from Paper VI.
The deadline checker records the active posterior section and the actual
conditional-mean estimate. -/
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

/-- The next task is chosen from the paid history, and its section is
taken at the observed values. No latent label is an input to selection. -/
def historySection (g : (ι → α) → ℝ) (H : PaidHistory ι α) : (ι → α) → ℝ :=
  H.foldl (fun f p => sect f p.1 p.2) g

def selectPosterior (select : ℕ → PaidHistory ι α → (ι → α) → ℝ)
    (k : ℕ) (H : PaidHistory ι α) (s : Posterior ι α Θ) : Posterior ι α Θ :=
  ⟨s.read,s.weight,historySection (select k H) H⟩

/-- A report must be the active section and its actual Bayes estimate,
with its unnormalized variance below the corresponding deadline bound.
Every report advances the stage, and the next target is chosen anew
using exactly the retained paid history. -/
def deadlineOK (P : Θ → ι → α → ℝ)
    (select : ℕ → PaidHistory ι α → (ι → α) → ℝ) (τ : ℕ → ℝ) :
    ℕ → ℕ → PaidHistory ι α → Posterior ι α Θ → Schedule ι α → Prop
  | _, h, _, _, .done => h = 0
  | k, h, H, s, .report g y next =>
      0 < h ∧ g = s.target ∧ y = mmean P s.weight s.target ∧
        risk P s ≤ τ k*mass s ∧
        deadlineOK P select τ (k+1) (h-1) H (selectPosterior select (k+1) H s) next
  | k, h, H, s, .read j next =>
      ∀ b, deadlineOK P select τ k h (H ++ [(j,b)]) (child P s j b) (next b)

theorem attach_deadlineOK (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a)
    (select : ℕ → PaidHistory ι α → (ι → α) → ℝ) (τ : ℕ → ℝ)
    (k h : ℕ)
    (next : PaidHistory ι α → Posterior ι α Θ → Schedule ι α)
    (hn : ∀ H z, (∀ θ, 0 ≤ z.weight θ) →
      deadlineOK P select τ (k+1) h H (selectPosterior select (k+1) H z) (next H z))
    (H : PaidHistory ι α) (s : Posterior ι α Θ) (hv : ∀ θ, 0 ≤ s.weight θ)
    (t : DTree ι α) (ht : legal P s t) (he : exits P (τ k) s t) :
    deadlineOK P select τ k (h+1) H s (attachStage P next H s t) := by
  induction t generalizing H s with
  | leaf y bad =>
      change y = mmean P s.weight s.target at ht
      exact ⟨by omega,rfl,ht,he,by simpa using hn H s hv⟩
  | node j ts ih =>
      exact fun b => ih b _ _ (fun θ => mul_nonneg (hv θ) (hP0 θ j b)) (ht.2 b) (he b)

/-- Exact sum of stage-private costs for a finite horizon. -/
noncomputable def privateSum (L : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | h+1, k => L k+privateSum L h (k+1)

/-- Actual normalized-mixture stage policy interface. It is local to
one selected posterior, not an assumption of the desired causal result. -/
def StageExists (P : Θ → ι → α → ℝ)
    (R : ℕ → Finset ι) (select : ℕ → PaidHistory ι α → (ι → α) → ℝ)
    (τ L : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ k H z, (∀ θ, 0 ≤ z.weight θ) →
    let s := selectPosterior select k H z
    ∃ t : DTree ι α, legal P s t ∧ releasedTree P (R k) s t ∧
      exits P (τ k) s t ∧
      expectedReads P s t+B*frontier P (entropyCost P) s t ≤
        L k*mass s+B*entropyCost P s

/-- Finite horizon induction on the actual paid-history continuation.
The one residual information charge survives every target reset. -/
theorem assemble_history_schedule (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : ℕ → Finset ι) (select : ℕ → PaidHistory ι α → (ι → α) → ℝ)
    (τ L : ℕ → ℝ) (B : ℝ)
    (hstage : StageExists P R select τ L B) :
    ∀ (h k : ℕ) (H : PaidHistory ι α) (z : Posterior ι α Θ),
      (∀ θ, 0 ≤ z.weight θ) →
      ∃ tree : Schedule ι α,
        scheduleLegal R k z.read tree ∧
        deadlineOK P select τ k h H (selectPosterior select k H z) tree ∧
        scheduleExpected P z.weight tree+B*scheduleFinalInfo P z.read z.weight tree ≤
          privateSum L h k*mass z+B*entropyCost P z := by
  classical
  intro h
  induction h with
  | zero =>
      intro k H z hv
      exact ⟨.done,True.intro,rfl,by simp [privateSum,scheduleExpected,scheduleFinalInfo,entropyCost]⟩
  | succ h ih =>
      intro k H z hv
      let s := selectPosterior select k H z
      obtain ⟨t,ht,hr,he,hcost⟩ := hstage k H z hv
      let Q (H' : PaidHistory ι α) (z' : Posterior ι α Θ) (u : Schedule ι α) : Prop :=
        scheduleLegal R (k+1) z'.read u ∧
        deadlineOK P select τ (k+1) h H' (selectPosterior select (k+1) H' z') u ∧
        scheduleExpected P z'.weight u+B*scheduleFinalInfo P z'.read z'.weight u ≤
          privateSum L h (k+1)*mass z'+B*entropyCost P z'
      have hex (H' : PaidHistory ι α) (z' : Posterior ι α Θ)
          (hz : ∀ θ, 0 ≤ z'.weight θ) : ∃ u, Q H' z' u :=
        ih (k+1) H' z' hz
      let next (H' : PaidHistory ι α) (z' : Posterior ι α Θ) : Schedule ι α :=
        if hz : ∀ θ, 0 ≤ z'.weight θ then (hex H' z' hz).choose else .done
      have hn (H' : PaidHistory ι α) (z' : Posterior ι α Θ)
          (hz : ∀ θ, 0 ≤ z'.weight θ) : Q H' z' (next H' z') := by
        simpa [next,hz] using (hex H' z' hz).choose_spec
      have hvs : ∀ θ, 0 ≤ s.weight θ := hv
      refine ⟨attachStage P next H s t,?_,?_,?_⟩
      · exact attach_legal P R k next (fun H' z' hz => (hn H' z' hz).1)
          hP0 H s hvs t hr
      · exact attach_deadlineOK P hP0 select τ k h next
          (fun H' z' hz => (hn H' z' hz).2.1) H s hvs t ht he
      · have hb := attach_budget P hP0 hP1 B (L k) (privateSum L h (k+1))
          next (fun H' z' hz => (hn H' z' hz).2.2) H s hvs t hcost
        exact hb

/-- One-budget conclusion for the actual assembled schedule.
The unresolved degree-stage and cap endpoints are not hidden here. -/
theorem assembled_schedule_budget (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : ℕ → Finset ι) (select : ℕ → PaidHistory ι α → (ι → α) → ℝ)
    (τ L : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hstage : StageExists P R select τ L B)
    (h : ℕ) (z : Posterior ι α Θ) (hv : ∀ θ, 0 ≤ z.weight θ)
    (hm : mass z = 1) (hr : z.read = ∅) :
    ∃ tree : Schedule ι α,
      scheduleLegal R 0 ∅ tree ∧
      deadlineOK P select τ 0 h [] (selectPosterior select 0 [] z) tree ∧
      (∀ x, scheduleReads tree x ≤ Fintype.card ι) ∧
      scheduleExpected P z.weight tree ≤ privateSum L h 0+B*Info P ∅ z.weight := by
  obtain ⟨tree,hl,hd,hb⟩ :=
    assemble_history_schedule P hP0 hP1 R select τ L B hstage h 0 [] z hv
  rw [hr] at hl
  refine ⟨tree,hl,hd,?_,?_⟩
  · intro x
    simpa using schedule_depth R 0 ∅ tree hl x
  · have hm' : Vs z.weight = 1 := hm
    apply schedule_budget_terminal P hP0 hP1 z.weight hv hm' tree _ B hB
    change scheduleExpected P z.weight tree+B*scheduleFinalInfo P ∅ z.weight tree ≤
      privateSum L h 0*mass z+B*Info P ∅ z.weight
    simpa [hr,entropyCost] using hb

#print axioms Nightfall.CausalObservation.attach_deadlineOK
#print axioms Nightfall.CausalObservation.assemble_history_schedule
#print axioms Nightfall.CausalObservation.assembled_schedule_budget
end Nightfall.CausalObservation
