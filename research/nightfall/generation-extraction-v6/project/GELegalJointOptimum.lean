import GELegalPolicy
import GEJointPearson

/-! Assemble the actual legal policy optimum with the actual joint-law
Pearson functional, preserving both endpoint conventions and the read budget. -/
namespace Nightfall.GEv6
open Finset
section
variable {X : Type*} {I A : Type} [Fintype X] [Fintype I] [Fintype A]
  [DecidableEq A] [DecidableEq I]

theorem bayes_tree_legal (obs : I → X → A) (f : X → ℝ) :
    ∀ (n : ℕ) (p : X → ℝ) (h : I → Option A) (t : ReadTree I A),
      Fits n t → LegalReadHistory h t →
      LegalReadHistory h (bayesTree obs f p t) := by
  intro n
  induction n with
  | zero =>
    intro p h t ht hl
    cases t with
    | stop a => trivial
    | read i next => exact False.elim ht
  | succ n ih =>
    intro p h t ht hl
    cases t with
    | stop a => trivial
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change h i = none ∧ ∀ a, LegalReadHistory (recordRead h i a) (next a) at hl
      change h i = none ∧ ∀ a, LegalReadHistory (recordRead h i a)
        (bayesTree obs f (restrictMass obs p i a) (next a))
      exact ⟨hl.1,fun a => ih _ _ _ (ht a) (hl.2 a)⟩

theorem legal_optimal_joint_pearson (obs : I → X → A) (f : X → ℝ)
    (n : ℕ) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (h0 : 0 < mean p f) (h1 : mean p f < 1) :
    ∃ t : ReadTree I A, Fits n t ∧ LegalReadHistory (fun _ => none) t ∧
      treeLoss obs f p (bayesTree obs f p t) = bestRisk obs f p n ∧
      bestRisk obs f p n = varianceMass p f -
        mean p f*(1-mean p f)*treeJointPearson obs f p (mean p f) t ∧
      ∀ u : ReadTree I A, Fits n u →
        treeJointPearson obs f p (mean p f) u ≤ treeJointPearson obs f p (mean p f) t := by
  obtain ⟨t,ht,hl,he,_⟩ := legal_optimal_risk obs f n p hp
  have hf := bayesTree_fits obs f n p t ht
  have hi := bayesTree_improves obs f n p t hp ht
  rw [he] at hi
  have hm : bestRisk obs f p n ≤ treeLoss obs f p (bayesTree obs f p t) :=
    (bestTree_spec obs f n p hp).2 _ hf
  have he' := le_antisymm hi hm
  have hχ := actual_joint_pearson_risk obs f n p t hp ht h0 h1
  rw [he'] at hχ
  refine ⟨t,ht,hl,he',hχ,?_⟩
  intro u hu
  have hu' := actual_joint_pearson_risk obs f n p u hp hu h0 h1
  have hle : bestRisk obs f p n ≤ treeLoss obs f p (bayesTree obs f p u) :=
    (bestTree_spec obs f n p hp).2 _ (bayesTree_fits obs f n p u hu)
  rw [hu', hχ] at hle
  by_contra! hn
  have hpos : 0 < mean p f*(1-mean p f) := mul_pos h0 (sub_pos.mpr h1)
  have hlt := mul_lt_mul_of_pos_left hn hpos
  linarith

/-- The finite randomized policy bound remains exact for the smaller legal
class, since it contains a deterministic policy attaining the same value. -/
theorem legal_randomized_optimum {S : Type*} [Fintype S]
    (obs : I → X → A) (f : X → ℝ) (p : X → ℝ) (n : ℕ)
    (hp : ∀ x, 0 ≤ p x) :
    ∃ t : ReadTree I A, Fits n t ∧ LegalReadHistory (fun _ => none) t ∧
      treeLoss obs f p t = bestRisk obs f p n ∧
      ∀ (w : S → ℝ) (T : S → ReadTree I A),
        (∀ s, 0 ≤ w s) → (∑ s, w s = 1) →
        (∀ s, Fits n (T s)) → (∀ s, LegalReadHistory (fun _ => none) (T s)) →
        treeLoss obs f p t ≤ ∑ s, w s * treeLoss obs f p (T s) := by
  obtain ⟨t,ht,hl,he,_⟩ := legal_optimal_risk obs f n p hp
  refine ⟨t,ht,hl,he,?_⟩
  intro w T hw hw1 hT _
  rw [he]
  exact randomized_risk_bound obs f p n hp w hw hw1 T hT

theorem legal_endpoint_zero (obs : I → X → A) (f : X → ℝ)
    (n : ℕ) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : mass p = 1) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hm : mean p f = 0 ∨ mean p f = 1) :
    ∃ t : ReadTree I A, Fits n t ∧ LegalReadHistory (fun _ => none) t ∧
      treeLoss obs f p t = 0 ∧ bestRisk obs f p n = 0 := by
  obtain ⟨t,ht,hl,he,_⟩ := legal_optimal_risk obs f n p hp
  have hz := optimal_risk_endpoint_zero obs f n p hp hp1 hf hm
  exact ⟨t,ht,hl,he.trans hz,hz⟩

end
end Nightfall.GEv6
