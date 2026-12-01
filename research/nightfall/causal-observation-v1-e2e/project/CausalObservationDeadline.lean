import CausalObservationCap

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

/-- Replacing the selected target at a deadline changes neither the paid
coordinates nor the residual law. Target selection is a function of the
actual paid history, not of the latent variable. -/
def retarget (s : Posterior ι α Θ) (g : (ι → α) → ℝ) : Posterior ι α Θ :=
  ⟨s.read,s.weight,g⟩

def scheduleReports (P : Θ → ι → α → ℝ) :
    List ℝ → (Θ → ℝ) → Schedule ι α → Prop
  | [], _, .done => True
  | _::_, _, .done => False
  | [], _, .report _ _ _ => False
  | τ::rest, v, .report g c next =>
      c = mmean P v g ∧ mvar P v g ≤ τ*Vs v ∧ scheduleReports P rest v next
  | ts, v, .read j next => ∀ b, scheduleReports P ts (upd P v j b) (next b)

theorem attach_reports (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a)
    (τ : ℝ) (ts : List ℝ)
    (next : PaidHistory ι α → Posterior ι α Θ → Schedule ι α)
    (hn : ∀ H z, (∀ θ, 0 ≤ z.weight θ) → scheduleReports P ts z.weight (next H z))
    (H : PaidHistory ι α) (s : Posterior ι α Θ) (hv : ∀ θ, 0 ≤ s.weight θ)
    (t : DTree ι α) (ht : legal P s t) (he : exits P τ s t) :
    scheduleReports P (τ::ts) s.weight (attachStage P next H s t) := by
  induction t generalizing H s with
  | leaf c b => exact ⟨ht,he,hn H s hv⟩
  | node j next' ih =>
    exact fun b => ih b _ _ (fun θ => mul_nonneg (hv θ) (hP0 θ j b))
      (ht.2 b) (he b)

/-- The private budgets are paid once per deadline, while the common
coefficient multiplies the residual information exactly once. -/
structure Deadline where
  tolerance : ℝ
  privateCost : ℝ
  sharedCost : ℝ

def privateSum : List Deadline → ℝ
  | [] => 0
  | a::as => a.privateCost + privateSum as

def tolerances (ds : List Deadline) : List ℝ := ds.map Deadline.tolerance

/-- Per-deadline proof obligation is an actual stage constructor over the
source law. It is not an assumption of the combined main theorem. -/
def StageConstruction (P : Θ → ι → α → ℝ) (R : ℕ → Finset ι)
    (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ))
    (k : ℕ) (a : Deadline) : Prop :=
  ∀ H s, (∀ θ, 0 ≤ s.weight θ) →
    let z := retarget s (select k H)
    ∃ t : DTree ι α,
      legal P z t ∧ releasedTree P (R k) z t ∧ exits P a.tolerance z t ∧
      expectedReads P z t+a.sharedCost*frontier P (entropyCost P) z t ≤
        a.privateCost*mass z+a.sharedCost*entropyCost P z

def allStages (P : Θ → ι → α → ℝ) (R : ℕ → Finset ι)
    (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ)) :
    ℕ → List Deadline → Prop
  | _, [] => True
  | k, a::as => StageConstruction P R select k a ∧ allStages P R select (k+1) as

theorem compose_deadlines (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : ℕ → Finset ι) (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ))
    (B : ℝ) (ds : List Deadline) :
    ∀ k H (s : Posterior ι α Θ), (∀ θ, 0 ≤ s.weight θ) →
      allStages P R select k ds → (∀ a ∈ ds, a.sharedCost ≤ B) →
      ∃ tree : Schedule ι α, scheduleLegal R k s.read tree ∧
        scheduleReports P (tolerances ds) s.weight tree ∧
        scheduleExpected P s.weight tree+B*scheduleFinalInfo P s.read s.weight tree ≤
          privateSum ds*mass s+B*entropyCost P s := by
  classical
  induction ds with
  | nil =>
      intro k H s hv ha hb
      refine ⟨.done,True.intro,True.intro,?_⟩
      simp [scheduleExpected,scheduleFinalInfo,privateSum,entropyCost]
  | cons a as ih =>
      intro k H s hv ha hb
      let z := retarget s (select k H)
      obtain ⟨t,ht,hr,he,hcost⟩ := ha.1 H s hv
      have hcost' := widen_stage_budget P hP0 hP1 z hv t ht
        a.sharedCost B a.privateCost (hb a (by simp)) hcost
      have hex (H' : PaidHistory ι α) (s' : Posterior ι α Θ)
          (hv' : ∀ θ, 0 ≤ s'.weight θ) :
          ∃ tree : Schedule ι α, scheduleLegal R (k+1) s'.read tree ∧
            scheduleReports P (tolerances as) s'.weight tree ∧
            scheduleExpected P s'.weight tree+B*scheduleFinalInfo P s'.read s'.weight tree ≤
              privateSum as*mass s'+B*entropyCost P s' :=
        ih (k+1) H' s' hv' ha.2 (fun b hb' => hb b (by simp [hb']))
      let next (H' : PaidHistory ι α) (s' : Posterior ι α Θ) : Schedule ι α :=
        if h : ∀ θ, 0 ≤ s'.weight θ then (hex H' s' h).choose else .done
      have hn (H' : PaidHistory ι α) (s' : Posterior ι α Θ)
          (hv' : ∀ θ, 0 ≤ s'.weight θ) :
          scheduleLegal R (k+1) s'.read (next H' s') ∧
            scheduleReports P (tolerances as) s'.weight (next H' s') ∧
            scheduleExpected P s'.weight (next H' s')+
              B*scheduleFinalInfo P s'.read s'.weight (next H' s') ≤
              privateSum as*mass s'+B*entropyCost P s' := by
        simpa [next,hv'] using (hex H' s' hv').choose_spec
      let tree := attachStage P next H z t
      refine ⟨tree,?_,?_,?_⟩
      · exact attach_legal P R k next (fun H' s' h => (hn H' s' h).1) hP0 H z hv t hr
      · exact attach_reports P hP0 a.tolerance (tolerances as) next
          (fun H' s' h => (hn H' s' h).2.1) H z hv t ht he
      · exact attach_budget P hP0 hP1 B a.privateCost (privateSum as) next
          (fun H' s' h => (hn H' s' h).2.2) H z hv t hcost'

/-- The deterministic policy constructed by finite induction has all
deadline reports, never reads a coordinate twice, and pays the shared
residual-information coefficient once. The stage constructors are
discharged separately by the two profile mechanisms. -/
theorem causal_composition_terminal (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : ℕ → Finset ι) (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ))
    (B : ℝ) (hB : 0 ≤ B) (ds : List Deadline)
    (v : Θ → ℝ) (hv : ∀ θ, 0 ≤ v θ) (hv1 : Vs v = 1)
    (hs : allStages P R select 0 ds) (hb : ∀ a ∈ ds, a.sharedCost ≤ B) :
    ∃ tree : Schedule ι α, scheduleLegal R 0 ∅ tree ∧
      scheduleReports P (tolerances ds) v tree ∧
      (∀ x, scheduleReads tree x ≤ Fintype.card ι) ∧
      scheduleExpected P v tree ≤ privateSum ds+B*Info P ∅ v := by
  let s : Posterior ι α Θ := ⟨∅,v,fun _ => 0⟩
  obtain ⟨tree,ht,hr,hcost⟩ := compose_deadlines P hP0 hP1 R select B ds
    0 [] s hv hs hb
  refine ⟨tree,ht,hr,?_,?_⟩
  · intro x
    have h := schedule_depth R 0 ∅ tree ht x
    simpa using h
  · exact schedule_budget_terminal P hP0 hP1 v hv hv1 tree (privateSum ds) B hB hcost

/-- Actual guarded profile constructor. The floor refinement and the A=0
branch are separate from this real-budget statement. -/
theorem guarded_stage_construction (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : ℕ → Finset ι) (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ))
    (k r : ℕ) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hp : ∀ H s, (∀ θ, 0 ≤ s.weight θ) →
      GuardProfile (R k) r A (retarget s (select k H))) :
    StageConstruction P R select k ⟨τ,(r:ℝ)+A^2/(2*τ),A^2/τ⟩ := by
  intro H s hv
  obtain ⟨t,ht,hr,he,_,hc⟩ := guarded_stage P hP0 hP1 (R k) r A τ hA hτ
    (retarget s (select k H)) hv (hp H s hv)
  exact ⟨t,ht,hr,he,hc⟩

end Nightfall.CausalObservation
