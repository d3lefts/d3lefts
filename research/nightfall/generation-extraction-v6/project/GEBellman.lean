import GERisk

/-! Finite average-risk Bellman attainment using actual read trees.
No abstract assumption of an optimal policy or a target-blind certificate. -/
namespace Nightfall.GEv6
open Finset
section
variable {X : Type*} {I A : Type} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]

theorem zero_mass_atoms (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hz : mass p = 0) : ∀ x, p x = 0 := by
  classical
  intro x
  have h : p x ≤ mass p := by
    unfold mass
    exact Finset.single_le_sum (fun y _ => hp y) (mem_univ x)
  rw [hz] at h
  exact le_antisymm h (hp x)

theorem mean_optimal_all (p f : X → ℝ) (a : ℝ) (hp : ∀ x, 0 ≤ p x) :
    loss p f (mean p f) ≤ loss p f a := by
  by_cases hz : mass p = 0
  · have h := zero_mass_atoms p hp hz
    simp [loss, h]
  · exact posterior_mean_optimal p f a hp hz

theorem restrict_nonneg (obs : I → X → A) (p : X → ℝ) (i : I) (a : A)
    (hp : ∀ x, 0 ≤ p x) : ∀ x, 0 ≤ restrictMass obs p i a x := by
  intro x
  unfold restrictMass
  split <;> simp_all

/-- An actual minimum-risk finite tree exists for every nonnegative mass
function and every integer depth budget. -/
theorem risk_optimum_exists (obs : I → X → A) (f : X → ℝ) :
    ∀ (n : Nat) (p : X → ℝ), (∀ x, 0 ≤ p x) →
      ∃ t : ReadTree I A, Fits n t ∧
        ∀ u : ReadTree I A, Fits n u → treeLoss obs f p t ≤ treeLoss obs f p u := by
  classical
  intro n
  induction n with
  | zero =>
    intro p hp
    refine ⟨.stop (mean p f), trivial, ?_⟩
    intro u hu
    cases u with
    | stop a => exact mean_optimal_all p f a hp
    | read i next => exact False.elim hu
  | succ n ih =>
    intro p hp
    have hchild : ∀ (i : I) (a : A), ∃ t : ReadTree I A,
        Fits n t ∧ ∀ u : ReadTree I A, Fits n u →
          treeLoss obs f (restrictMass obs p i a) t ≤
            treeLoss obs f (restrictMass obs p i a) u := fun i a =>
      ih (restrictMass obs p i a) (restrict_nonneg obs p i a hp)
    choose T hfit hmin using hchild
    let cand : Option I → ReadTree I A := fun i =>
      match i with
      | none => .stop (mean p f)
      | some j => .read j (T j)
    have hcf : ∀ i, Fits (n+1) (cand i) := by
      intro i
      cases i with
      | none => exact trivial
      | some j => exact hfit j
    let v : Option I → ℝ := fun i => treeLoss obs f p (cand i)
    let S : Finset ℝ := Finset.univ.image v
    have hS : S.Nonempty := ⟨v none, Finset.mem_image.mpr ⟨none, mem_univ _, rfl⟩⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    have hbest (j : Option I) : v i ≤ v j := by
      rw [hi]
      exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨j, mem_univ _, rfl⟩)
    refine ⟨cand i, hcf i, ?_⟩
    intro u hu
    cases u with
    | stop a =>
      exact (hbest none).trans (mean_optimal_all p f a hp)
    | read j next =>
      change (∀ a, Fits n (next a)) at hu
      apply (hbest (some j)).trans
      change (∑ a, treeLoss obs f (restrictMass obs p j a) (T j a)) ≤
        ∑ a, treeLoss obs f (restrictMass obs p j a) (next a)
      exact Finset.sum_le_sum (fun a _ => hmin j a (next a) (hu a))

noncomputable def bestTree (obs : I → X → A) (f : X → ℝ)
    (n : Nat) (p : X → ℝ) : ReadTree I A := by
  classical
  exact if hp : ∀ x, 0 ≤ p x then
    Classical.choose (risk_optimum_exists obs f n p hp) else .stop 0

theorem bestTree_spec (obs : I → X → A) (f : X → ℝ)
    (n : Nat) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    Fits n (bestTree obs f n p) ∧
      ∀ u : ReadTree I A, Fits n u →
        treeLoss obs f p (bestTree obs f n p) ≤ treeLoss obs f p u := by
  classical
  unfold bestTree
  rw [dif_pos hp]
  exact Classical.choose_spec (risk_optimum_exists obs f n p hp)

noncomputable def bestRisk (obs : I → X → A) (f : X → ℝ)
    (p : X → ℝ) (n : Nat) : ℝ :=
  treeLoss obs f p (bestTree obs f n p)

theorem bellman_stop_bound (obs : I → X → A) (f : X → ℝ)
    (p : X → ℝ) (n : Nat) (hp : ∀ x, 0 ≤ p x) :
    bestRisk obs f p n ≤ loss p f (mean p f) :=
  (bestTree_spec obs f n p hp).2 (.stop (mean p f)) (by cases n <;> trivial)

theorem bellman_read_bound (obs : I → X → A) (f : X → ℝ)
    (p : X → ℝ) (n : Nat) (i : I) (hp : ∀ x, 0 ≤ p x) :
    bestRisk obs f p (n+1) ≤ ∑ a, bestRisk obs f (restrictMass obs p i a) n := by
  have ht : Fits (n+1) (.read i (fun a => bestTree obs f n (restrictMass obs p i a))) := by
    intro a
    exact (bestTree_spec obs f n _ (restrict_nonneg obs p i a hp)).1
  exact (bestTree_spec obs f (n+1) p hp).2 _ ht

end

/-- Exact within/between squared-risk decomposition over a finite partition
of the original source into unnormalized posterior masses. -/
theorem partition_risk_decomposition {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Y → X → ℝ) (f : X → ℝ) (m : ℝ)
    (hp : ∀ y x, 0 ≤ p y x) :
    (∑ y, loss (p y) f m) =
      (∑ y, loss (p y) f (mean (p y) f)) +
        ∑ y, mass (p y) * (mean (p y) f-m)^2 := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : mass (p y) = 0
  · have hz := zero_mass_atoms (p y) (hp y) h
    simp [loss, hz, h]
  · exact loss_decomposition (p y) f m (mean (p y) f)
      (posterior_centered (p y) f h)

end Nightfall.GEv6
