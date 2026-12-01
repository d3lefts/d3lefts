import CausalObservationStage

/-! Source-level composition of stage trees. The paid history is retained
explicitly, even when two histories have the same posterior masses.
The stage interface is discharged by actual per-profile constructions,
not by assuming the desired overall query bound. -/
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

abbrev PaidHistory (ι α : Type) := List (ι × α)

/-- Every query node records the real observed coordinate and symbol.
Report nodes retain the selected target and estimate without revealing data. -/
inductive Schedule (ι α : Type) where
  | done
  | report (target : (ι → α) → ℝ) (estimate : ℝ) (next : Schedule ι α)
  | read (j : ι) (next : α → Schedule ι α)

def scheduleLegal (R : ℕ → Finset ι) :
    ℕ → Finset ι → Schedule ι α → Prop
  | _, _, .done => True
  | t, B, .report _ _ next => scheduleLegal R (t+1) B next
  | t, B, .read j next =>
      j ∈ R t ∧ j ∉ B ∧ ∀ b, scheduleLegal R t (insert j B) (next b)

def scheduleReads : Schedule ι α → (ι → α) → ℕ
  | .done, _ => 0
  | .report _ _ next, x => scheduleReads next x
  | .read j next, x => 1+scheduleReads (next (x j)) x

noncomputable def scheduleExpected (P : Θ → ι → α → ℝ) :
    (Θ → ℝ) → Schedule ι α → ℝ
  | _, .done => 0
  | v, .report _ _ next => scheduleExpected P v next
  | v, .read j next => Vs v + ∑ b, scheduleExpected P (upd P v j b) (next b)

noncomputable def scheduleFinalInfo (P : Θ → ι → α → ℝ) :
    Finset ι → (Θ → ℝ) → Schedule ι α → ℝ
  | B, v, .done => Info P B v
  | B, v, .report _ _ next => scheduleFinalInfo P B v next
  | B, v, .read j next => ∑ b, scheduleFinalInfo P (insert j B) (upd P v j b) (next b)

/-- Attach the next history-selected task after each actual stage leaf. -/
def attachStage (P : Θ → ι → α → ℝ)
    (next : PaidHistory ι α → Posterior ι α Θ → Schedule ι α) :
    PaidHistory ι α → Posterior ι α Θ → DTree ι α → Schedule ι α
  | H, s, .leaf c _ => .report s.target c (next H s)
  | H, s, .node j ts => .read j fun b => attachStage P next
      (H ++ [(j,b)]) (child P s j b) (ts b)

noncomputable def historyFrontier (P : Θ → ι → α → ℝ)
    (F : PaidHistory ι α → Posterior ι α Θ → ℝ) :
    PaidHistory ι α → Posterior ι α Θ → DTree ι α → ℝ
  | H, s, .leaf _ _ => F H s
  | H, s, .node j ts => ∑ b, historyFrontier P F (H ++ [(j,b)]) (child P s j b) (ts b)

theorem historyFrontier_forget (P : Θ → ι → α → ℝ)
    (F : Posterior ι α Θ → ℝ) (H : PaidHistory ι α) (s : Posterior ι α Θ) (t : DTree ι α) :
    historyFrontier P (fun _ => F) H s t = frontier P F s t := by
  induction t generalizing H s with
  | leaf c b => rfl
  | node j ts ih => simp only [historyFrontier,frontier,ih]

theorem historyFrontier_add (P : Θ → ι → α → ℝ)
    (F G : PaidHistory ι α → Posterior ι α Θ → ℝ)
    (H : PaidHistory ι α) (s : Posterior ι α Θ) (t : DTree ι α) :
    historyFrontier P (fun H z => F H z+G H z) H s t =
      historyFrontier P F H s t+historyFrontier P G H s t := by
  induction t generalizing H s with
  | leaf c b => rfl
  | node j ts ih => simp only [historyFrontier,ih,Finset.sum_add_distrib]

theorem historyFrontier_smul (P : Θ → ι → α → ℝ) (c : ℝ)
    (F : PaidHistory ι α → Posterior ι α Θ → ℝ)
    (H : PaidHistory ι α) (s : Posterior ι α Θ) (t : DTree ι α) :
    historyFrontier P (fun H z => c*F H z) H s t =
      c*historyFrontier P F H s t := by
  induction t generalizing H s with
  | leaf v b => rfl
  | node j ts ih => simp only [historyFrontier,ih,Finset.mul_sum]

theorem historyFrontier_le (P : Θ → ι → α → ℝ) (hP0 : ∀ θ i a, 0 ≤ P θ i a)
    (F G : PaidHistory ι α → Posterior ι α Θ → ℝ)
    (h : ∀ H z, (∀ θ, 0 ≤ z.weight θ) → F H z ≤ G H z)
    (H : PaidHistory ι α) (s : Posterior ι α Θ) (hv : ∀ θ, 0 ≤ s.weight θ)
    (t : DTree ι α) :
    historyFrontier P F H s t ≤ historyFrontier P G H s t := by
  induction t generalizing H s with
  | leaf c b => exact h H s hv
  | node j ts ih => exact Finset.sum_le_sum fun b _ =>
      ih b _ _ (fun θ => mul_nonneg (hv θ) (hP0 θ j b))

theorem attach_expected (P : Θ → ι → α → ℝ)
    (next : PaidHistory ι α → Posterior ι α Θ → Schedule ι α)
    (H : PaidHistory ι α) (s : Posterior ι α Θ) (t : DTree ι α) :
    scheduleExpected P s.weight (attachStage P next H s t) =
      expectedReads P s t+
        historyFrontier P (fun H z => scheduleExpected P z.weight (next H z)) H s t := by
  induction t generalizing H s with
  | leaf c b => simp [attachStage,scheduleExpected,expectedReads,historyFrontier]
  | node j ts ih =>
      simp only [attachStage,scheduleExpected,expectedReads,historyFrontier,ih,
        Finset.sum_add_distrib,child,mass]
      ring

theorem attach_finalInfo (P : Θ → ι → α → ℝ)
    (next : PaidHistory ι α → Posterior ι α Θ → Schedule ι α)
    (H : PaidHistory ι α) (s : Posterior ι α Θ) (t : DTree ι α) :
    scheduleFinalInfo P s.read s.weight (attachStage P next H s t) =
      historyFrontier P (fun H z => scheduleFinalInfo P z.read z.weight (next H z)) H s t := by
  induction t generalizing H s with
  | leaf c b => rfl
  | node j ts ih => simp only [attachStage,scheduleFinalInfo,historyFrontier,ih,child]

theorem attach_legal (P : Θ → ι → α → ℝ)
    (R : ℕ → Finset ι) (k : ℕ)
    (next : PaidHistory ι α → Posterior ι α Θ → Schedule ι α)
    (hn : ∀ H z, (∀ θ, 0 ≤ z.weight θ) → scheduleLegal R (k+1) z.read (next H z))
    (hP0 : ∀ θ i a, 0 ≤ P θ i a)
    (H : PaidHistory ι α) (s : Posterior ι α Θ) (hv : ∀ θ, 0 ≤ s.weight θ)
    (t : DTree ι α) (ht : releasedTree P (R k) s t) :
    scheduleLegal R k s.read (attachStage P next H s t) := by
  induction t generalizing H s with
  | leaf c b => exact hn H s hv
  | node j ts ih => exact ⟨ht.1,ht.2.1,fun b =>
      ih b _ _ (fun θ => mul_nonneg (hv θ) (hP0 θ j b)) (ht.2.2 b)⟩

theorem schedule_depth (R : ℕ → Finset ι) (k : ℕ) (B : Finset ι)
    (t : Schedule ι α) (ht : scheduleLegal R k B t) (x : ι → α) :
    scheduleReads t x+B.card ≤ Fintype.card ι := by
  induction t generalizing k B with
  | done => simpa [scheduleReads] using Finset.card_le_univ B
  | report g c next ih => exact ih (k+1) B ht
  | read j next ih =>
      have hh := ih (x j) k (insert j B) (ht.2.2 (x j))
      rw [Finset.card_insert_of_notMem ht.2.1] at hh
      simp only [scheduleReads]
      omega

theorem scheduleFinalInfo_nonneg (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (B : Finset ι) (v : Θ → ℝ) (hv : ∀ θ, 0 ≤ v θ)
    (t : Schedule ι α) : 0 ≤ scheduleFinalInfo P B v t := by
  induction t generalizing B v with
  | done => exact info_nonneg P hP0 hP1 _ B v rfl hv
  | report g c next ih => exact ih B v hv
  | read j next ih => exact Finset.sum_nonneg fun b _ =>
      ih b (insert j B) _ (fun θ => mul_nonneg (hv θ) (hP0 θ j b))

/-- The exact finite composition step. Both the current stage and the
continuation use one global residual entropy budget at coefficient B.
The continuation may be chosen separately for every paid history. -/
theorem attach_budget (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (B L M : ℝ)
    (next : PaidHistory ι α → Posterior ι α Θ → Schedule ι α)
    (hn : ∀ H z, (∀ θ, 0 ≤ z.weight θ) →
      scheduleExpected P z.weight (next H z)+B*scheduleFinalInfo P z.read z.weight (next H z) ≤
        M*mass z+B*entropyCost P z)
    (H : PaidHistory ι α) (s : Posterior ι α Θ) (hv : ∀ θ, 0 ≤ s.weight θ)
    (t : DTree ι α)
    (ht : expectedReads P s t+B*frontier P (entropyCost P) s t ≤ L*mass s+B*entropyCost P s) :
    scheduleExpected P s.weight (attachStage P next H s t)+
      B*scheduleFinalInfo P s.read s.weight (attachStage P next H s t) ≤
        (L+M)*mass s+B*entropyCost P s := by
  have h := historyFrontier_le P hP0
    (fun H z => scheduleExpected P z.weight (next H z)+B*scheduleFinalInfo P z.read z.weight (next H z))
    (fun _ z => M*mass z+B*entropyCost P z) hn H s hv t
  rw [historyFrontier_add,historyFrontier_smul,historyFrontier_forget,frontier_add,
    frontier_smul,frontier_smul,frontier_mass P hP1] at h
  rw [attach_expected,attach_finalInfo]
  linarith only [h,ht]

/-- Widen the shared coefficient from a stage-specific one to the
global maximum. No extra information is charged at report nodes. -/
theorem widen_stage_budget (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (s : Posterior ι α Θ) (hv : ∀ θ, 0 ≤ s.weight θ)
    (t : DTree ι α) (ht : legal P s t) (b B L : ℝ) (hb : b ≤ B)
    (h : expectedReads P s t+b*frontier P (entropyCost P) s t ≤
      L*mass s+b*entropyCost P s) :
    expectedReads P s t+B*frontier P (entropyCost P) s t ≤
      L*mass s+B*entropyCost P s := by
  have hi := frontier_info_noninc P hP0 hP1 s t hv ht
  have hh := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hb)
  nlinarith only [hh,h]

/-- Main shared-budget arithmetic after actual stage construction.
A future terminal uses this theorem with the finite schedule returned
by repeated attachStage. -/
theorem schedule_budget_terminal (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (v : Θ → ℝ) (hv : ∀ θ, 0 ≤ v θ) (hv1 : Vs v = 1)
    (tree : Schedule ι α) (L B : ℝ) (hB : 0 ≤ B)
    (h : scheduleExpected P v tree+B*scheduleFinalInfo P ∅ v tree ≤ L*Vs v+B*Info P ∅ v) :
    scheduleExpected P v tree ≤ L+B*Info P ∅ v := by
  have hn := mul_nonneg hB (scheduleFinalInfo_nonneg P hP0 hP1 ∅ v hv tree)
  rw [hv1,mul_one] at h
  linarith only [h,hn]

#print axioms Nightfall.CausalObservation.attach_expected
#print axioms Nightfall.CausalObservation.attach_legal
#print axioms Nightfall.CausalObservation.attach_budget
#print axioms Nightfall.CausalObservation.widen_stage_budget
#print axioms Nightfall.CausalObservation.schedule_budget_terminal
end Nightfall.CausalObservation
