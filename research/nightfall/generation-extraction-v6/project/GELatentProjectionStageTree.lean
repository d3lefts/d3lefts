import GELatentProjectionReachedDrift
import GELatentProjectionPolicyFrontier

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype T] [DecidableEq T] [Nonempty T]

/-- A legal state retains the paid set, unnormalized Bayes weights, and
the actual section of the bounded target, with unchanged degree cap. -/
structure BayesStage (I A T : Type) [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (d : ℕ) where
  paid : Finset I
  weight : T → ℝ
  target : (I → A) → ℝ
  nonneg : ∀ θ, 0 ≤ weight θ
  fixed : ∀ i ∈ paid, Inv target i
  bounded : ∀ x, 0 ≤ target x ∧ target x ≤ 1
  degree : HasProdDegreeLE target d

variable (P : T → I → A → ℝ) (h0 : ∀ θ i a,0 ≤ P θ i a)
  (h1 : ∀ θ i,∑ a,P θ i a=1) {d : ℕ}

def BayesStage.child (s : BayesStage I A T d) (j : I) (a : A) : BayesStage I A T d where
  paid := insert j s.paid
  weight := upd P s.weight j a
  target := sect s.target j a
  nonneg := fun θ => mul_nonneg (s.nonneg θ) (h0 θ j a)
  fixed := by
    intro i hi
    rcases Finset.mem_insert.mp hi with hij | hi
    · subst i
      exact inv_sect_self s.target j a
    · by_cases he : i = j
      · subst i; exact inv_sect_self s.target j a
      · exact inv_sect (s.fixed i hi) j he a
  bounded := fun x => s.bounded (Function.update x j a)
  degree := deg_sect s.degree j a

def StageDrift (s : BayesStage I A T d) (j : I) : Prop :=
  let v := mvar P s.weight s.target / Vs s.weight
  Vs s.weight * Real.sqrt (3*(v/2)^5/(12500*(Real.pi^2*(d:ℝ)^2)^6)) ≤
    posteriorEnergy P s.weight s.target -
      ∑ b,posteriorEnergy P (upd P s.weight j b) (sect s.target j b) ∨
  Vs s.weight * (v^3/(93312*(Real.pi^2*(d:ℝ)^2)*((d:ℝ)^2)^2)) <
    Info P s.paid s.weight - ∑ b,Info P (insert j s.paid) (upd P s.weight j b)

include h0 h1 in
theorem stage_drift_exists (hd : 0 < d) (s : BayesStage I A T d)
    (h : 0 < mvar P s.weight s.target) :
    ∃ j, j ∉ s.paid ∧ StageDrift P s j := by
  have hm := Vs_pos_of_var P s.weight s.nonneg s.target 0 (by simpa using h)
  exact reached_bayes_read_drift P h0 h1 s.paid s.weight s.nonneg hm
    s.target s.fixed s.bounded d hd s.degree h

def stageChoice (hd : 0 < d) (s : BayesStage I A T d) :
    Option {j : I // j ∉ s.paid ∧ StageDrift P s j} := by
  classical
  exact if h : 0 < mvar P s.weight s.target then
    some ⟨(stage_drift_exists P h0 h1 hd s h).choose,
      (stage_drift_exists P h0 h1 hd s h).choose_spec⟩ else none

theorem stageChoice_stop (hd : 0 < d) (s : BayesStage I A T d)
    (h : stageChoice P h0 h1 hd s = none) : mvar P s.weight s.target ≤ 0 := by
  by_contra! hp
  simp [stageChoice,hp] at h

def stageNext (hd : 0 < d) (s : BayesStage I A T d) :
    Option (A → BayesStage I A T d) :=
  (stageChoice P h0 h1 hd s).map fun j => BayesStage.child P h0 s j.val

theorem stageNext_mass (hd : 0 < d) (s : BayesStage I A T d)
    (kids : A → BayesStage I A T d) (h : stageNext P h0 h1 hd s = some kids) :
    (∑ b,Vs (kids b).weight) = Vs s.weight := by
  cases he : stageChoice P h0 h1 hd s with
  | none => simp [stageNext,he] at h
  | some j =>
    have hk : BayesStage.child P h0 s j.val = kids := by simpa [stageNext,he] using h
    subst kids
    exact Vs_upd_sum P h1 s.weight j.val

def stageTree (hd : 0 < d) : ℕ → BayesStage I A T d → DTree I A
  | 0,s => .leaf (mmean P s.weight s.target) false
  | n+1,s => match stageChoice P h0 h1 hd s with
    | none => .leaf (mmean P s.weight s.target) false
    | some j => .node j.val fun b => stageTree hd n (BayesStage.child P h0 s j.val b)

theorem stageTree_depth (hd : 0 < d) (n : ℕ) (s : BayesStage I A T d) (x : I → A) :
    (stageTree P h0 h1 hd n s).queries x ≤ n := by
  induction n generalizing s with
  | zero => simp [stageTree,DTree.queries]
  | succ n ih =>
    cases he : stageChoice P h0 h1 hd s with
    | none => simp [stageTree,he,DTree.queries]
    | some j =>
      simp only [stageTree,he,DTree.queries]
      exact Nat.succ_le_succ (ih (BayesStage.child P h0 s j.val (x j.val)))

theorem stageTree_invariance (hd : 0 < d) (n : ℕ) (s : BayesStage I A T d) (i : I)
    (hi : i ∈ s.paid) : Inv (stageTree P h0 h1 hd n s).eval i := by
  intro x b
  induction n generalizing s with
  | zero => simp [stageTree,DTree.eval]
  | succ n ih =>
    cases he : stageChoice P h0 h1 hd s with
    | none => simp [stageTree,he,DTree.eval]
    | some j =>
      have hne : j.val ≠ i := fun e => j.property.1 (e.symm ▸ hi)
      have hu : Function.update x i b j.val = x j.val := Function.update_of_ne hne _ _
      simp only [stageTree,he,DTree.eval,hu]
      exact ih _ (Finset.mem_insert_of_mem hi)

theorem stageTree_exact_risk (hd : 0 < d) (n : ℕ) (s : BayesStage I A T d) :
    Ex P s.weight (fun x => (s.target x - (stageTree P h0 h1 hd n s).eval x)^2) =
      frontierSum (stageNext P h0 h1 hd) (fun z => mvar P z.weight z.target) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases he : stageChoice P h0 h1 hd s with
    | none => simp only [stageTree,he,stageNext,Option.map_none,frontierSum,DTree.eval,mvar]
    | some j =>
      let H := fun b x =>
        (sect s.target j.val b x -
          (stageTree P h0 h1 hd n (BayesStage.child P h0 s j.val b)).eval x)^2
      have hH : ∀ c x b, H c (Function.update x j.val b) = H c x := by
        intro c x b
        dsimp only [H]
        rw [inv_sect_self s.target j.val c x b,
          stageTree_invariance P h0 h1 hd n _ j.val (Finset.mem_insert_self _ _) x b]
      have hsplit := Ex_split P h1 s.weight j.val H hH
      simp only [stageTree,he,DTree.eval,stageNext,Option.map_some,frontierSum]
      simp only [H,sect_self] at hsplit
      rw [hsplit]
      exact Finset.sum_congr rfl fun b _ => ih (BayesStage.child P h0 s j.val b)

end
end Nightfall.GEv6.LatentProjection
