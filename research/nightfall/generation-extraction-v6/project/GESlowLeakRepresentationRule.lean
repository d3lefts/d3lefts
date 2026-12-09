import GESlowLeakRestrictionClosure

namespace Nightfall.GEv6
open Finset Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A J B : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
  [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]

/-- L0: the stopping rule is justified by the variance at the true
posterior mean, not by an oracle for optimal observation cost. -/
theorem resolved_rule_observation_cost (p : (I → A) → ℝ) (d : ℕ) (τ : ℝ)
    (h : ∀ f : (I → A) → ℝ, (∀ x,0 ≤ f x ∧ f x ≤ 1) → HasProdDegreeLE f d →
      loss p f (mean p f) ≤ τ) :
    ObservationCostAt p d τ 0 := by
  intro f hb hd
  exact ⟨.stop (mean p f), trivial, h f hb hd⟩

/-- A decoder may return any latent alphabet symbol, but all of its
queries are original coordinate reads. -/
inductive RecoveryTree (I A B : Type) where
  | done : B → RecoveryTree I A B
  | read : I → (A → RecoveryTree I A B) → RecoveryTree I A B

def recoveryFits : ℕ → RecoveryTree I A B → Prop
  | _, .done _ => True
  | 0, .read _ _ => False
  | n+1, .read _ next => ∀ a, recoveryFits n (next a)

def recoveryEval (x : I → A) : RecoveryTree I A B → B
  | .done b => b
  | .read i next => recoveryEval x (next (x i))

def recoveryBind (next : B → ReadTree I A) :
    RecoveryTree I A B → ReadTree I A
  | .done b => next b
  | .read i more => .read i (fun a => recoveryBind next (more a))

theorem recoveryBind_fits (next : B → ReadTree I A) (m : ℕ)
    (hn : ∀ b,Fits m (next b)) (r : ℕ) (t : RecoveryTree I A B)
    (ht : recoveryFits r t) : Fits (r+m) (recoveryBind next t) := by
  induction t generalizing r with
  | done b => exact fits_weaken_73 (next b) (by omega) (hn b)
  | read i more ih =>
    cases r with
    | zero => exact False.elim ht
    | succ r =>
      rw [Nat.succ_add]
      exact fun a => ih a r (ht a)

theorem recoveryBind_eval (next : B → ReadTree I A) (x : I → A)
    (t : RecoveryTree I A B) :
    evalRead (fun i (x : I → A) => x i) x (recoveryBind next t) =
      evalRead (fun i (x : I → A) => x i) x (next (recoveryEval x t)) := by
  induction t with
  | done => rfl
  | read i more ih => exact ih (x i)

def substituteRecovery (rec : J → RecoveryTree I A B) :
    ReadTree J B → ReadTree I A
  | .stop z => .stop z
  | .read j next => recoveryBind (fun b => substituteRecovery rec (next b)) (rec j)

theorem substituteRecovery_fits (rec : J → RecoveryTree I A B) (r : ℕ)
    (hr : ∀ j,recoveryFits r (rec j)) (t : ReadTree J B) (n : ℕ) (ht : Fits n t) :
    Fits (r*n) (substituteRecovery rec t) := by
  induction t generalizing n with
  | stop =>
    by_cases h : r*n=0
    · rw [h]; trivial
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [hk]; trivial
  | read j next ih =>
    cases n with
    | zero => exact False.elim ht
    | succ n =>
      change Fits (r*(n+1)) (recoveryBind (fun b => substituteRecovery rec (next b)) (rec j))
      rw [Nat.mul_succ, Nat.add_comm (r*n)]
      exact recoveryBind_fits _ (r*n) (fun b => ih b n (ht b)) r _ (hr j)

theorem substituteRecovery_eval (rec : J → RecoveryTree I A B)
    (x : I → A) (y : J → B) (hrec : ∀ j,recoveryEval x (rec j)=y j)
    (t : ReadTree J B) :
    evalRead (fun i (x : I → A) => x i) x (substituteRecovery rec t) =
      evalRead (fun j (y : J → B) => y j) y t := by
  induction t with
  | stop => rfl
  | read j next ih =>
    change evalRead _ x (recoveryBind (fun b => substituteRecovery rec (next b)) (rec j)) =
      evalRead _ y (next (y j))
    rw [recoveryBind_eval,hrec]
    exact ih (y j)

/-- R1: pay exactly the decoder depth times the latent certificate
depth. Correctness needs recovery only on the positive source support. -/
theorem representation_rule_observation_cost
    (p : (I → A) → ℝ) (ν : (J → B) → ℝ) (enc : (J → B) → I → A)
    (hν : ∀ y,0 ≤ ν y) (hpush : ∀ x,p x = sliceMass enc ν x)
    (b r d n : ℕ) (τ : ℝ)
    (degree : ∀ f : (I → A) → ℝ, HasProdDegreeLE f d →
      HasProdDegreeLE (f ∘ enc) (b*d))
    (rec : J → RecoveryTree I A B) (hr : ∀ j,recoveryFits r (rec j))
    (hrec : ∀ y,0 < ν y → ∀ j,recoveryEval (enc y) (rec j)=y j)
    (hcert : ObservationCostAt ν (b*d) τ n) :
    ObservationCostAt p d τ (r*n) := by
  intro f hf hd
  obtain ⟨t,ht,herr⟩ := hcert (f ∘ enc) (fun y => hf (enc y)) (degree f hd)
  refine ⟨substituteRecovery rec t,substituteRecovery_fits rec r hr t n ht,?_⟩
  rw [treeLoss_eq_original_mse] at herr ⊢
  have hp : ∀ g : (I → A) → ℝ, (∑ x,p x*g x) = ∑ y,ν y*g (enc y) := by
    intro g
    simp_rw [hpush,sliceMass,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single (enc y)]
    · simp
    · intro x _ hn
      simp [hn,Ne.symm hn]
    · simp
  rw [hp]
  refine le_trans (le_of_eq ?_) herr
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : 0 < ν y
  · rw [substituteRecovery_eval rec _ y (hrec y hy) t]
    rfl
  · have hz : ν y = 0 := le_antisymm (le_of_not_gt hy) (hν y)
    simp [hz]

end
end Nightfall.GEv6
