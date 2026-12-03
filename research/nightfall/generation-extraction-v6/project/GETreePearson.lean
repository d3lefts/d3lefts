import GEAdaptiveRisk

/-! Section 12.1: exact task-relative Pearson information of an actual
adaptive tree. The recursive sum enumerates its terminal transcripts,
including zero-mass leaves, with a fixed root Bernoulli parameter.
This avoids treating the set of transcripts as an independently supplied
finite partition or presupposing a solver's optimum. -/
namespace Nightfall.GEv6
open Finset

section
variable {X : Type*} {I A : Type} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]

noncomputable def treeBetween (obs : I → X → A) (f : X → ℝ)
    (p : X → ℝ) (m : ℝ) : ReadTree I A → ℝ
  | .stop _ => mass p * (mean p f - m)^2
  | .read i next => ∑ a, treeBetween obs f (restrictMass obs p i a) m (next a)

/-- Pearson contribution for each actual terminal transcript. The
parameter m is the prior Bernoulli mean, fixed along the entire tree. -/
noncomputable def treePearson (obs : I → X → A) (f : X → ℝ)
    (p : X → ℝ) (m : ℝ) : ReadTree I A → ℝ
  | .stop _ => mass p * ((mean p f-m)^2/m +
      ((1-mean p f)-(1-m))^2/(1-m))
  | .read i next => ∑ a, treePearson obs f (restrictMass obs p i a) m (next a)

theorem leaf_loss_split (p f : X → ℝ) (m : ℝ) (hp : ∀ x, 0 ≤ p x) :
    loss p f (mean p f) + mass p * (mean p f-m)^2 = loss p f m := by
  by_cases hz : mass p = 0
  · have he := zero_mass_atoms p hp hz
    simp [loss, he, hz]
  · have h := loss_decomposition p f m (mean p f) (posterior_centered p f hz)
    linarith

/-- Actual leafwise variance decomposition for any adaptive policy. -/
theorem tree_between_identity (obs : I → X → A) (f : X → ℝ) (m : ℝ) :
    ∀ (n : ℕ) (p : X → ℝ) (t : ReadTree I A),
      (∀ x, 0 ≤ p x) → Fits n t →
      treeLoss obs f p (bayesTree obs f p t) + treeBetween obs f p m t =
        loss p f m := by
  intro n
  induction n with
  | zero =>
    intro p t hp ht
    cases t with
    | stop a => exact leaf_loss_split p f m hp
    | read i next => exact False.elim ht
  | succ n ih =>
    intro p t hp ht
    cases t with
    | stop a => exact leaf_loss_split p f m hp
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change (∑ a, treeLoss obs f (restrictMass obs p i a)
        (bayesTree obs f (restrictMass obs p i a) (next a))) +
        (∑ a, treeBetween obs f (restrictMass obs p i a) m (next a)) =
        loss p f m
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ a, loss (restrictMass obs p i a) f m :=
          Finset.sum_congr rfl (fun a _ => ih _ _ (restrict_nonneg obs p i a hp) (ht a))
        _ = _ := sum_child_loss obs p f i m

/-- The unnormalized total Pearson sum is exactly the between-leaf
variance divided by the fixed prior Bernoulli variance. -/
theorem tree_pearson_scale (obs : I → X → A) (f : X → ℝ) (m : ℝ)
    (h0 : 0 < m) (h1 : m < 1) :
    ∀ (n : ℕ) (p : X → ℝ) (t : ReadTree I A), Fits n t →
      m*(1-m)*treePearson obs f p m t = treeBetween obs f p m t := by
  have hleaf (p : X → ℝ) :
      m*(1-m)*(mass p * ((mean p f-m)^2/m +
        ((1-mean p f)-(1-m))^2/(1-m))) =
          mass p*(mean p f-m)^2 := by
    rw [bernoulli_pearson (mean p f) m h0 h1]
    have hn : m*(1-m) ≠ 0 := mul_ne_zero h0.ne' (by linarith)
    field_simp [hn]
  intro n
  induction n with
  | zero =>
    intro p t ht
    cases t with
    | stop a => exact hleaf p
    | read i next => exact False.elim ht
  | succ n ih =>
    intro p t ht
    cases t with
    | stop a => exact hleaf p
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change m*(1-m)*(∑ a, treePearson obs f (restrictMass obs p i a) m (next a)) =
        ∑ a, treeBetween obs f (restrictMass obs p i a) m (next a)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => ih _ _ (ht a))

/-- For any fixed policy, replacing its estimates by posterior means
gives exactly prior variance minus prior Bernoulli variance times
its actual leaf-transcript Pearson information. -/
theorem actual_tree_pearson_risk (obs : I → X → A) (f : X → ℝ)
    (n : ℕ) (p : X → ℝ) (t : ReadTree I A) (hp : ∀ x, 0 ≤ p x)
    (ht : Fits n t) (h0 : 0 < mean p f) (h1 : mean p f < 1) :
    treeLoss obs f p (bayesTree obs f p t) =
      varianceMass p f - mean p f*(1-mean p f)*treePearson obs f p (mean p f) t := by
  have h := tree_between_identity obs f (mean p f) n p t hp ht
  rw [← tree_pearson_scale obs f (mean p f) h0 h1 n p t ht] at h
  unfold varianceMass
  linarith

theorem tree_gain_pearson (obs : I → X → A) (f : X → ℝ)
    (n : ℕ) (p : X → ℝ) (t : ReadTree I A) (hp : ∀ x, 0 ≤ p x)
    (ht : Fits n t) (h0 : 0 < mean p f) (h1 : mean p f < 1) :
    treeGain obs f p t =
      mean p f*(1-mean p f)*treePearson obs f p (mean p f) t := by
  have h := adaptive_gain_identity obs f n p t hp ht
  have he := actual_tree_pearson_risk obs f n p t hp ht h0 h1
  linarith

/-- Theorem 12.1's exact finite optimal-risk identity, expressed by an
attaining read tree and its maximum over every budget-feasible tree.
For a normalized source the recursive Pearson expression is the
Pearson divergence of the auxiliary Bernoulli and terminal transcript. -/
theorem optimal_tree_pearson (obs : I → X → A) (f : X → ℝ)
    (n : ℕ) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (h0 : 0 < mean p f) (h1 : mean p f < 1) :
    ∃ t : ReadTree I A, Fits n t ∧
      bestRisk obs f p n = varianceMass p f -
        mean p f*(1-mean p f)*treePearson obs f p (mean p f) t ∧
      ∀ u : ReadTree I A, Fits n u →
        treePearson obs f p (mean p f) u ≤ treePearson obs f p (mean p f) t := by
  obtain ⟨t, ht, he, hmax⟩ := optimal_gain_attained obs f n p hp
  have htχ := tree_gain_pearson obs f n p t hp ht h0 h1
  refine ⟨t, ht, ?_, ?_⟩
  · unfold bestGain at he
    linarith
  · intro u hu
    have huχ := tree_gain_pearson obs f n p u hp hu h0 h1
    have hle := hmax u hu
    rw [huχ, htχ] at hle
    by_contra! hn
    have hpos : 0 < mean p f * (1-mean p f) := mul_pos h0 (sub_pos.mpr h1)
    exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_left hn hpos)

theorem risk_nonnegative (obs : I → X → A) (f : X → ℝ) :
    ∀ (n : ℕ) (p : X → ℝ) (t : ReadTree I A), (∀ x, 0 ≤ p x) →
      Fits n t → 0 ≤ treeLoss obs f p t := by
  intro n
  induction n with
  | zero =>
    intro p t hp ht
    cases t with
    | stop a => exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _)
    | read i next => exact False.elim ht
  | succ n ih =>
    intro p t hp ht
    cases t with
    | stop a => exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _)
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change 0 ≤ ∑ a, treeLoss obs f (restrictMass obs p i a) (next a)
      exact Finset.sum_nonneg fun a _ => ih _ _ (restrict_nonneg obs p i a hp) (ht a)

theorem optimal_risk_endpoint_zero (obs : I → X → A) (f : X → ℝ)
    (n : ℕ) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : mass p = 1) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hm : mean p f = 0 ∨ mean p f = 1) :
    bestRisk obs f p n = 0 := by
  have hlo : 0 ≤ bestRisk obs f p n :=
    risk_nonnegative obs f n p _ hp (bestTree_spec obs f n p hp).1
  have hhi := bellman_stop_bound obs f p n hp
  rcases hm with hm | hm
  · have hsum : ∑ x, p x * f x = 0 := by
      simpa [mean, hp1] using hm
    rw [hm, zero_mean_risk p f hp (fun x => (hf x).1) hsum] at hhi
    exact le_antisymm hhi hlo
  · have hsum : ∑ x, p x * f x = 1 := by
      simpa [mean, hp1] using hm
    have hsum' : ∑ x, p x * (1-f x) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
      change mass p - 1 = 0
      rw [hp1, sub_self]
    rw [hm, one_mean_risk p f hp (fun x => (hf x).2) hsum'] at hhi
    exact le_antisymm hhi hlo

end
end Nightfall.GEv6
