import GETreePearson

/-! Joint Bernoulli/actual terminal-transcript Pearson bridge.
Each terminal path carries the original source restricted by all
observations on that path. The two joint atom masses are obtained by
summing p(x) f(x) and p(x) (1-f(x)), not by postulating a posterior.
Zero-mass atoms contribute zero under real division's zero convention. -/
namespace Nightfall.GEv6
open Finset
section
variable {X : Type*} {I A : Type} [Fintype X] [Fintype I] [Fintype A]
  [DecidableEq A]

noncomputable def jointOne (q f : X → ℝ) : ℝ := ∑ x, q x * f x
noncomputable def jointZero (q f : X → ℝ) : ℝ := ∑ x, q x * (1-f x)

theorem joint_bernoulli_marginal (q f : X → ℝ) :
    jointOne q f + jointZero q f = mass q := by
  unfold jointOne jointZero mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem joint_bernoulli_nonnegative (q f : X → ℝ)
    (hq : ∀ x, 0 ≤ q x) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ jointOne q f ∧ 0 ≤ jointZero q f := by
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hq x) (hf x).1
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hq x) (sub_nonneg.mpr (hf x).2)

theorem joint_one_posterior (q f : X → ℝ) (hq : ∀ x, 0 ≤ q x) :
    jointOne q f = mass q * mean q f := by
  by_cases hz : mass q = 0
  · have he := zero_mass_atoms q hq hz
    simp [jointOne, he, hz]
  · unfold jointOne mean
    field_simp [hz]

theorem joint_zero_posterior (q f : X → ℝ) (hq : ∀ x, 0 ≤ q x) :
    jointZero q f = mass q * (1-mean q f) := by
  have h := joint_bernoulli_marginal q f
  rw [joint_one_posterior q f hq] at h
  linarith

/-- Literal two joint-vs-product Pearson terms of a terminal leaf. -/
noncomputable def jointLeafPearson (q f : X → ℝ) (m : ℝ) : ℝ :=
    (jointOne q f - mass q*m)^2/(mass q*m) +
    (jointZero q f - mass q*(1-m))^2/(mass q*(1-m))

theorem joint_leaf_pearson_eq (q f : X → ℝ) (m : ℝ)
    (hq : ∀ x, 0 ≤ q x) (h0 : 0 < m) (h1 : m < 1) :
    jointLeafPearson q f m = mass q * ((mean q f-m)^2/m +
      ((1-mean q f)-(1-m))^2/(1-m)) := by
  unfold jointLeafPearson
  rw [joint_one_posterior q f hq, joint_zero_posterior q f hq]
  by_cases hz : mass q = 0
  · simp [hz]
  · have hm : 1-m ≠ 0 := by linarith
    field_simp [hz, h0.ne', hm] <;> ring

/-- The sum is indexed by actual terminal paths, via recursion over
the observation alphabet at each read. -/
noncomputable def treeJointPearson (obs : I → X → A) (f : X → ℝ)
    (q : X → ℝ) (m : ℝ) : ReadTree I A → ℝ
  | .stop _ => jointLeafPearson q f m
  | .read i next => ∑ a, treeJointPearson obs f (restrictMass obs q i a) m (next a)

theorem tree_joint_pearson_eq (obs : I → X → A) (f : X → ℝ) (m : ℝ)
    (h0 : 0 < m) (h1 : m < 1) :
    ∀ (n : ℕ) (q : X → ℝ) (t : ReadTree I A),
      (∀ x, 0 ≤ q x) → Fits n t →
      treeJointPearson obs f q m t = treePearson obs f q m t := by
  intro n
  induction n with
  | zero =>
    intro q t hq ht
    cases t with
    | stop a => exact joint_leaf_pearson_eq q f m hq h0 h1
    | read i next => exact False.elim ht
  | succ n ih =>
    intro q t hq ht
    cases t with
    | stop a => exact joint_leaf_pearson_eq q f m hq h0 h1
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change (∑ a, treeJointPearson obs f (restrictMass obs q i a) m (next a)) =
        ∑ a, treePearson obs f (restrictMass obs q i a) m (next a)
      exact Finset.sum_congr rfl (fun a _ =>
        ih _ _ (restrict_nonneg obs q i a hq) (ht a))

/-- Sum of any linear terminal weight on the original source. -/
noncomputable def treeJointTotal (obs : I → X → A) (g : X → ℝ)
    (q : X → ℝ) : ReadTree I A → ℝ
  | .stop _ => jointOne q g
  | .read i next => ∑ a, treeJointTotal obs g (restrictMass obs q i a) (next a)

theorem joint_child_total (obs : I → X → A) (q g : X → ℝ) (i : I) :
    (∑ a, jointOne (restrictMass obs q i a) g) = jointOne q g := by
  classical
  unfold jointOne restrictMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul, zero_mul]
  simp [eq_comm]

theorem tree_joint_total (obs : I → X → A) (g : X → ℝ) :
    ∀ (n : ℕ) (q : X → ℝ) (t : ReadTree I A), Fits n t →
      treeJointTotal obs g q t = jointOne q g := by
  intro n
  induction n with
  | zero =>
    intro q t ht
    cases t with
    | stop a => rfl
    | read i next => exact False.elim ht
  | succ n ih =>
    intro q t ht
    cases t with
    | stop a => rfl
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change (∑ a, treeJointTotal obs g (restrictMass obs q i a) (next a)) = _
      calc
        _ = ∑ a, jointOne (restrictMass obs q i a) g :=
          Finset.sum_congr rfl (fun a _ => ih _ _ (ht a))
        _ = _ := joint_child_total obs q g i

/-- Both Bernoulli marginals of the actual joint law are the stated
prior probabilities, including when some terminal transcripts have zero mass. -/
theorem tree_joint_prior (obs : I → X → A) (f p : X → ℝ)
    (n : ℕ) (t : ReadTree I A) (hp : mass p = 1)
    (hq : ∀ x, 0 ≤ p x) (ht : Fits n t) :
    treeJointTotal obs f p t = mean p f ∧
    treeJointTotal obs (fun x => 1-f x) p t = 1-mean p f := by
  constructor
  · rw [tree_joint_total obs f n p t ht, joint_one_posterior p f hq, hp, one_mul]
  · rw [tree_joint_total obs (fun x => 1-f x) n p t ht]
    change jointZero p f = _
    rw [joint_zero_posterior p f hq, hp, one_mul]

theorem actual_joint_pearson_risk (obs : I → X → A) (f : X → ℝ)
    (n : ℕ) (p : X → ℝ) (t : ReadTree I A) (hp : ∀ x, 0 ≤ p x)
    (ht : Fits n t) (h0 : 0 < mean p f) (h1 : mean p f < 1) :
    treeLoss obs f p (bayesTree obs f p t) =
      varianceMass p f - mean p f*(1-mean p f)*
        treeJointPearson obs f p (mean p f) t := by
  rw [tree_joint_pearson_eq obs f (mean p f) h0 h1 n p t hp ht]
  exact actual_tree_pearson_risk obs f n p t hp ht h0 h1

theorem optimal_joint_pearson (obs : I → X → A) (f : X → ℝ)
    (n : ℕ) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (h0 : 0 < mean p f) (h1 : mean p f < 1) :
    ∃ t : ReadTree I A, Fits n t ∧
      bestRisk obs f p n = varianceMass p f -
        mean p f*(1-mean p f)*treeJointPearson obs f p (mean p f) t ∧
      ∀ u : ReadTree I A, Fits n u →
        treeJointPearson obs f p (mean p f) u ≤ treeJointPearson obs f p (mean p f) t := by
  obtain ⟨t, ht, he, hmax⟩ := optimal_tree_pearson obs f n p hp h0 h1
  refine ⟨t, ht, ?_, ?_⟩
  · rw [tree_joint_pearson_eq obs f (mean p f) h0 h1 n p t hp ht]
    exact he
  · intro u hu
    rw [tree_joint_pearson_eq obs f (mean p f) h0 h1 n p u hp hu,
      tree_joint_pearson_eq obs f (mean p f) h0 h1 n p t hp ht]
    exact hmax u hu

end
end Nightfall.GEv6
