import GEBellman

/-! Section 12.1: adaptive posterior risk and gain on actual finite
read trees. All masses are unnormalized, so zero-mass paths need no
division by their probability. At the root p is a probability law. -/
namespace Nightfall.GEv6
open Finset
section
variable {X : Type*} {I A : Type} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]

noncomputable def varianceMass (p f : X → ℝ) : ℝ :=
  loss p f (mean p f)

theorem sum_child_loss (obs : I → X → A) (p f : X → ℝ) (i : I) (m : ℝ) :
    (∑ a, loss (restrictMass obs p i a) f m) = loss p f m := by
  classical
  unfold loss restrictMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul, zero_mul]
  simp [eq_comm]

noncomputable def readGain (obs : I → X → A) (p f : X → ℝ) (i : I) : ℝ :=
  ∑ a, mass (restrictMass obs p i a) *
    (mean (restrictMass obs p i a) f - mean p f)^2

theorem readGain_nonneg (obs : I → X → A) (p f : X → ℝ) (i : I)
    (hp : ∀ x, 0 ≤ p x) : 0 ≤ readGain obs p f i := by
  unfold readGain
  apply Finset.sum_nonneg
  intro a _
  apply mul_nonneg _ (sq_nonneg _)
  exact Finset.sum_nonneg fun x _ => restrict_nonneg obs p i a hp x

/-- Exact conditional law of total variance for every coordinate read. -/
theorem read_variance_split (obs : I → X → A) (p f : X → ℝ) (i : I)
    (hp : ∀ x, 0 ≤ p x) :
    varianceMass p f =
      (∑ a, varianceMass (restrictMass obs p i a) f) + readGain obs p f i := by
  unfold varianceMass readGain
  rw [← sum_child_loss obs p f i (mean p f)]
  exact partition_risk_decomposition
    (fun a => restrictMass obs p i a) f (mean p f)
    (fun a => restrict_nonneg obs p i a hp)

noncomputable def bayesTree (obs : I → X → A) (f : X → ℝ) (p : X → ℝ) :
    ReadTree I A → ReadTree I A
  | .stop _ => .stop (mean p f)
  | .read i next => .read i (fun a => bayesTree obs f (restrictMass obs p i a) (next a))

theorem bayesTree_fits (obs : I → X → A) (f : X → ℝ) :
    ∀ (n : ℕ) (p : X → ℝ) (t : ReadTree I A), Fits n t →
      Fits n (bayesTree obs f p t) := by
  intro n
  induction n with
  | zero =>
    intro p t ht
    cases t with
    | stop a => trivial
    | read i next => exact False.elim ht
  | succ n ih =>
    intro p t ht
    cases t with
    | stop a => trivial
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change ∀ a, Fits n (bayesTree obs f (restrictMass obs p i a) (next a))
      intro a
      exact ih _ _ (ht a)

theorem bayesTree_improves (obs : I → X → A) (f : X → ℝ) :
    ∀ (n : ℕ) (p : X → ℝ) (t : ReadTree I A),
      (∀ x, 0 ≤ p x) → Fits n t →
      treeLoss obs f p (bayesTree obs f p t) ≤ treeLoss obs f p t := by
  intro n
  induction n with
  | zero =>
    intro p t hp ht
    cases t with
    | stop a => exact mean_optimal_all p f a hp
    | read i next => exact False.elim ht
  | succ n ih =>
    intro p t hp ht
    cases t with
    | stop a => exact mean_optimal_all p f a hp
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change (∑ a, treeLoss obs f (restrictMass obs p i a)
          (bayesTree obs f (restrictMass obs p i a) (next a))) ≤
        ∑ a, treeLoss obs f (restrictMass obs p i a) (next a)
      exact Finset.sum_le_sum fun a _ =>
        ih _ _ (restrict_nonneg obs p i a hp) (ht a)

noncomputable def treeGain (obs : I → X → A) (f : X → ℝ) (p : X → ℝ) :
    ReadTree I A → ℝ
  | .stop _ => 0
  | .read i next => readGain obs p f i +
      ∑ a, treeGain obs f (restrictMass obs p i a) (next a)

/-- Exact telescoping of all posterior gains on every feasible adaptive
tree, rather than a fixed nonadaptive schedule. -/
theorem adaptive_gain_identity (obs : I → X → A) (f : X → ℝ) :
    ∀ (n : ℕ) (p : X → ℝ) (t : ReadTree I A),
      (∀ x, 0 ≤ p x) → Fits n t →
      treeLoss obs f p (bayesTree obs f p t) + treeGain obs f p t =
        varianceMass p f := by
  intro n
  induction n with
  | zero =>
    intro p t hp ht
    cases t with
    | stop a => simp [bayesTree, treeLoss, treeGain, varianceMass]
    | read i next => exact False.elim ht
  | succ n ih =>
    intro p t hp ht
    cases t with
    | stop a => simp [bayesTree, treeLoss, treeGain, varianceMass]
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      have hc (a : A) := ih (restrictMass obs p i a) (next a)
        (restrict_nonneg obs p i a hp) (ht a)
      have hs := read_variance_split obs p f i hp
      change (∑ a, treeLoss obs f (restrictMass obs p i a)
          (bayesTree obs f (restrictMass obs p i a) (next a))) +
        (readGain obs p f i +
          ∑ a, treeGain obs f (restrictMass obs p i a) (next a)) =
        varianceMass p f
      rw [hs, ← Finset.sum_congr rfl (fun a _ => hc a), Finset.sum_add_distrib]
      ring

def GainCertificate (obs : I → X → A) (f : X → ℝ)
    (U : (X → ℝ) → ℕ → ℝ) : Prop :=
  (∀ p n, (∀ x, 0 ≤ p x) → 0 ≤ U p n) ∧
  (∀ p n i, (∀ x, 0 ≤ p x) →
    readGain obs p f i + (∑ a, U (restrictMass obs p i a) n) ≤ U p (n+1))

theorem gain_certificate_sound (obs : I → X → A) (f : X → ℝ)
    (U : (X → ℝ) → ℕ → ℝ) (hU : GainCertificate obs f U) :
    ∀ (n : ℕ) (p : X → ℝ) (t : ReadTree I A), (∀ x, 0 ≤ p x) →
      Fits n t → treeGain obs f p t ≤ U p n := by
  intro n
  induction n with
  | zero =>
    intro p t hp ht
    cases t with
    | stop a => exact hU.1 p 0 hp
    | read i next => exact False.elim ht
  | succ n ih =>
    intro p t hp ht
    cases t with
    | stop a => exact hU.1 p (n+1) hp
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change readGain obs p f i +
        (∑ a, treeGain obs f (restrictMass obs p i a) (next a)) ≤ U p (n+1)
      exact (add_le_add_right (Finset.sum_le_sum fun a _ =>
        ih _ _ (restrict_nonneg obs p i a hp) (ht a)) _).trans (hU.2 p n i hp)

end

section Optimal
variable {X : Type*} {I A : Type} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]

noncomputable def bestGain (obs : I → X → A) (f : X → ℝ) (p : X → ℝ)
    (n : ℕ) : ℝ := varianceMass p f - bestRisk obs f p n

/-- Matching gain certificate, constructed from finite Bellman attainment.
Every candidate action is constrained, not just an optimizer's chosen action. -/
theorem bestGain_certificate (obs : I → X → A) (f : X → ℝ) :
    GainCertificate obs f (bestGain obs f) := by
  constructor
  · intro p n hp
    unfold bestGain varianceMass
    exact sub_nonneg.mpr (bellman_stop_bound obs f p n hp)
  · intro p n i hp
    unfold bestGain
    rw [Finset.sum_sub_distrib, read_variance_split obs p f i hp]
    have h := bellman_read_bound obs f p n i hp
    linarith

theorem optimal_gain_attained (obs : I → X → A) (f : X → ℝ)
    (n : ℕ) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    ∃ t : ReadTree I A, Fits n t ∧
      treeGain obs f p t = bestGain obs f p n ∧
      ∀ u : ReadTree I A, Fits n u →
        treeGain obs f p u ≤ treeGain obs f p t := by
  classical
  let t := bestTree obs f n p
  have ht := (bestTree_spec obs f n p hp).1
  have hfit := bayesTree_fits obs f n p t ht
  have himp := bayesTree_improves obs f n p t hp ht
  have hmin := (bestTree_spec obs f n p hp).2 (bayesTree obs f p t) hfit
  have he : treeLoss obs f p (bayesTree obs f p t) =
      bestRisk obs f p n := le_antisymm himp hmin
  have hgain := adaptive_gain_identity obs f n p t hp ht
  rw [he] at hgain
  have hg : treeGain obs f p t = bestGain obs f p n := by
    unfold bestGain
    linarith
  refine ⟨t, ht, hg, ?_⟩
  intro u hu
  rw [hg]
  exact gain_certificate_sound obs f _ (bestGain_certificate obs f) n p u hp hu

/-- The matching lower-risk certificate on nonnegative mass beliefs.
This is the unnormalized version of the manuscript's positive-mass table. -/
theorem optimal_risk_certificate (obs : I → X → A) (f : X → ℝ) :
    (∀ p n a, (∀ x, 0 ≤ p x) → bestRisk obs f p n ≤ loss p f a) ∧
    (∀ p n i, (∀ x, 0 ≤ p x) →
      bestRisk obs f p (n+1) ≤ ∑ a, bestRisk obs f (restrictMass obs p i a) n) := by
  constructor
  · intro p n a hp
    exact (bellman_stop_bound obs f p n hp).trans (mean_optimal_all p f a hp)
  · intro p n i hp
    exact bellman_read_bound obs f p n i hp

/-- Finite randomized policies are mixtures of deterministic feasible trees.
Such a mixture cannot improve optimal risk. -/
theorem randomized_risk_bound {S : Type*} [Fintype S]
    (obs : I → X → A) (f : X → ℝ) (p : X → ℝ) (n : ℕ)
    (hp : ∀ x, 0 ≤ p x) (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hw1 : ∑ s, w s = 1) (T : S → ReadTree I A) (hT : ∀ s, Fits n (T s)) :
    bestRisk obs f p n ≤ ∑ s, w s * treeLoss obs f p (T s) := by
  calc
    _ = (∑ s, w s) * bestRisk obs f p n := by rw [hw1, one_mul]
    _ = ∑ s, w s * bestRisk obs f p n := by rw [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left ((bestTree_spec obs f n p hp).2 (T s) (hT s)) (hw s)
end Optimal

section Transcript
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

def transcriptMass (c : X → Y) (p : X → ℝ) (y : Y) : X → ℝ :=
  fun x => if c x = y then p x else 0

theorem transcript_partition_loss (c : X → Y) (p f : X → ℝ) (m : ℝ) :
    (∑ y, loss (transcriptMass c p y) f m) = loss p f m := by
  classical
  unfold loss transcriptMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul, zero_mul]
  simp [eq_comm]

noncomputable def posteriorRisk (c : X → Y) (p f : X → ℝ) : ℝ :=
  ∑ y, varianceMass (transcriptMass c p y) f

noncomputable def transcriptPearson (c : X → Y) (p f : X → ℝ) : ℝ :=
  ∑ y, mass (transcriptMass c p y) *
    ((mean (transcriptMass c p y) f - mean p f)^2 / mean p f +
      ((1-mean (transcriptMass c p y) f)-(1-mean p f))^2/(1-mean p f))

/-- For every finite deterministic transcript, the posterior Bayes risk
is exactly the prior variance minus the weighted Bernoulli Pearson gain.
The denominator-free endpoint cases are handled by the risk definition. -/
theorem transcript_pearson_identity (c : X → Y) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h0 : 0 < mean p f) (h1 : mean p f < 1) :
    posteriorRisk c p f =
      varianceMass p f - mean p f*(1-mean p f)*transcriptPearson c p f := by
  have hnon : ∀ y x, 0 ≤ transcriptMass c p y x := by
    intro y x
    unfold transcriptMass
    split <;> simp_all
  have h := partition_risk_decomposition (transcriptMass c p) f (mean p f) hnon
  rw [transcript_partition_loss] at h
  have hχ := pearson_weighted
    (fun y => mass (transcriptMass c p y)) (fun y => mean (transcriptMass c p y) f)
    (mean p f) h0 h1
  unfold posteriorRisk varianceMass transcriptPearson
  linarith

theorem zero_mean_risk (p f : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hf : ∀ x, 0 ≤ f x) (hm : ∑ x, p x * f x = 0) :
    loss p f 0 = 0 := by
  classical
  unfold loss
  apply Finset.sum_eq_zero
  intro x _
  have hle : p x * f x ≤ ∑ z, p z * f z :=
    Finset.single_le_sum (fun z _ => mul_nonneg (hp z) (hf z)) (mem_univ x)
  rw [hm] at hle
  have hz := le_antisymm hle (mul_nonneg (hp x) (hf x))
  rw [sub_zero, pow_two, ← mul_assoc, hz, zero_mul]

theorem one_mean_risk (p f : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hf : ∀ x, f x ≤ 1) (hm : ∑ x, p x * (1-f x) = 0) :
    loss p f 1 = 0 := by
  have hz := zero_mean_risk p (fun x => 1-f x) hp (fun x => sub_nonneg.mpr (hf x)) hm
  unfold loss at *
  convert hz using 1
  apply Finset.sum_congr rfl
  intro x _
  ring

end Transcript
end Nightfall.GEv6
