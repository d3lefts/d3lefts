import GESlowLeakIntegerWitness
import GEMixWynerComposition

namespace Nightfall.GEv6
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.RowBound
open Classical
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

def evalRead {X : Type} (obs : I → X → A) (x : X) : ReadTree I A → ℝ
  | .stop z => z
  | .read i next => evalRead obs x (next (obs i x))

def evalRecorded (r : ReadTree I A) (w : List (I × A)) : ℝ :=
  match r with
  | .stop z => z
  | .read _ next => match w with
    | [] => 0
    | (_,a)::s => evalRecorded (next a) s

theorem eval_on_recorded_path {X : Type} (obs : I → X → A) (x : X) (r : ReadTree I A) :
    evalRecorded r (readTranscript obs x r) = evalRead obs x r := by
  induction r with
  | stop => rfl
  | read i next ih => exact ih (obs i x)

theorem treeLoss_eq_original_mse {X : Type} [Fintype X]
    (obs : I → X → A) (f : X → ℝ) :
    ∀ (r : ReadTree I A) (p : X → ℝ),
    treeLoss obs f p r = ∑ x, p x * (f x-evalRead obs x r)^2 := by
  intro r
  induction r with
  | stop => intro p; rfl
  | read i next ih =>
    intro p
    simp only [treeLoss,ih]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp only [restrictMass,ite_mul,zero_mul]
    rw [Finset.sum_eq_single (obs i x)]
    · simp [evalRead]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

def generalBoundedClip : ℕ → DTree I A → ReadTree I A
  | _, .leaf v _ => .stop (Mix.clipUnit v)
  | 0, .node _ _ => .stop 0
  | k+1, .node i next => .read i (fun b => generalBoundedClip k (next b))

theorem general_bounded_clip_fits (k : ℕ) (r : DTree I A) : Fits k (generalBoundedClip k r) := by
  induction k generalizing r with
  | zero => cases r <;> trivial
  | succ k ih =>
    cases r with
    | leaf => trivial
    | node i next => exact fun b => ih (next b)

theorem general_bounded_clip_eval (r : DTree I A) (x : I → A) :
    ∀ k, r.queries x ≤ k →
      evalRead (fun i (y : I → A) => y i) x (generalBoundedClip k r) =
        Mix.clipUnit (r.eval x) := by
  induction r with
  | leaf v b => intro k _; cases k <;> rfl
  | node i next ih =>
    intro k hk
    cases k with
    | zero =>
      change (next (x i)).queries x + 1 ≤ 0 at hk
      omega
    | succ k =>
      change (next (x i)).queries x + 1 ≤ k+1 at hk
      exact ih (x i) k (by omega)

def ObservationCostAt (p : (I → A) → ℝ) (d : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  ∀ f : (I → A) → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → HasProdDegreeLE f d →
    ∃ r : ReadTree I A, Fits n r ∧ treeLoss (fun i x => x i) f p r ≤ δ

theorem wyner_general_observation_cost [Nonempty A] (p : (I → A) → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (n : ℕ) (hn : 0 < n)
    (s : ℝ) (hs : wynerGen p < s) (δ : ℝ)
    (hcap : ((Real.pi ^ 2 * (d : ℝ) ^ 2 / 2) / (2 * gam d τ) +
        s / (etaC d τ ^ 2 * w0C (Real.pi ^ 2 * (d : ℝ) ^ 2 / 2) d τ)) / n
        + τ / ε^2 + ε^2 ≤ δ) :
    ObservationCostAt p d δ n := by
  intro f hunit hdegree
  obtain ⟨t, hread, htail⟩ := route1_wyner_general p hp0 hp1 f hunit d hd hdegree τ hτ hτ1 ε hε n hn s hs
  refine ⟨generalBoundedClip n t,general_bounded_clip_fits n t,?_⟩
  rw [treeLoss_eq_original_mse]
  simp_rw [fun x => general_bounded_clip_eval t x n (hread x)]
  calc
    _ ≤ ∑ x, p x * (ε^2 + (if ε < |f x - t.eval x| then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left
        (Mix.clipped_squared_loss_le _ _ _ (hunit x).1 (hunit x).2 hε.le) (hp0 x)
    _ = ε^2 + ∑ x, p x * (if ε < |f x - t.eval x| then 1 else 0) := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp1,one_mul]
    _ ≤ δ := by linarith

/-- The observation cost is the least depth satisfying the actual
universal target requirement, and the attained tree is used in the
latent approximation bound. -/
theorem slow_leak_minimum_observation {T : Type} [Fintype T]
    (d n : ℕ) (τ η ρ γ : ℝ)
    (w : T → ℝ) (Q : T → (I → A) → ℝ)
    (hw0 : ∀ t,0 ≤ w t) (hw1 : ∑ t,w t = 1)
    (hQ0 : ∀ t x,0 ≤ Q t x) (hQ1 : ∀ t,∑ x,Q t x = 1)
    (hbudget : ObservationCostAt (mixture w Q) d τ n)
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (hcap : ∀ q ≤ n, ∀ r : ReadTree I A, Fits q r →
      reachableReadLeak (fun i (x : I → A) => x i) ρ w Q r)
    (u : T → ℝ) (hu0 : ∀ t,0 ≤ u t) (hu1 : ∀ t,u t ≤ 1)
    (f : (I → A) → ℝ) (hunit : ∀ x,0 ≤ f x ∧ f x ≤ 1) (hd : HasProdDegreeLE f d)
    (hf : (∑ t,∑ x,w t * Q t x * (u t-f x)^2) ≤ η)
    (hgap : (Real.sqrt τ + Real.sqrt η)^2 ≤
      (∑ t,w t * u t^2 - (∑ t,w t * u t)^2) - γ) :
    ∃ q : ℕ, IsLeast {k | ObservationCostAt (mixture w Q) d τ k} q ∧ q ≤ n ∧
      0 < ρ ∧ 2*γ/ρ ≤ (q:ℝ) := by
  classical
  have hex : ∃ k, ObservationCostAt (mixture w Q) d τ k := ⟨n,hbudget⟩
  let q := Nat.find hex
  have hq : ObservationCostAt (mixture w Q) d τ q := Nat.find_spec hex
  have hmin (k : ℕ) (hk : ObservationCostAt (mixture w Q) d τ k) : q ≤ k :=
    Nat.find_min' hex hk
  have hqn := hmin n hbudget
  refine ⟨q,⟨hq,fun k hk => hmin k hk⟩,hqn,?_⟩
  obtain ⟨r,hfit,hrisk⟩ := hq f hunit hd
  let obs : I → (I → A) → A := fun i x => x i
  let est : ↥(possibleReadTranscripts r) → ℝ := fun h => evalRecorded r h.1
  apply actual_slow_leak_latent_approximation obs r q w Q hw0 hw1 hQ0 hQ1 hfit
    u hu0 hu1 f est ρ γ η τ hρ hγ hη hτ (hcap q hqn r hfit) hf _ hgap
  have hest (x : I → A) : est (treeTranscript obs r x) = evalRead obs x r :=
    eval_on_recorded_path obs x r
  simp only [hest]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [treeLoss_eq_original_mse] at hrisk
  exact hrisk

end
end Nightfall.GEv6
