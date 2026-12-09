import GESlowLeakLiteralWynerLeaf
import WynerLocalitySimulationBoundary

namespace Nightfall.GEv6
open Finset Nightfall.Route1Polylog Nightfall.WynerLocality
open Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nonempty A]

/-- L12: a fixed finite product mixture supplies a literal logarithmic
cardinality charge, with no optimization over the latent representation. -/
theorem product_mixture_rule_observation_cost (p : (I → A) → ℝ)
    (d M : ℕ) (τ : ℝ) (hd : 1 ≤ d) (ht : 0 < τ) (ht1 : τ ≤ 1)
    (w : Fin M → ℝ) (Q : Fin M → I → A → ℝ)
    (hw0 : ∀ θ,0 ≤ w θ) (hw1 : ∑ θ,w θ=1)
    (hQ0 : ∀ θ i a,0 ≤ Q θ i a) (hQ1 : ∀ θ i,∑ a,Q θ i a=1)
    (hν : ∀ x,p x=∑ θ,w θ*prodMass (Q θ) x) :
    ObservationCostAt p d τ ⌈slowLeakBudgetPolynomial d (1/τ)*(1+Real.log (M:ℝ))⌉₊ := by
  have hp0 (x : I → A) : 0 ≤ p x := by
    rw [hν]
    exact sum_nonneg fun θ _ => mul_nonneg (hw0 θ) (by
      unfold prodMass
      exact prod_nonneg fun i _ => hQ0 θ i (x i))
  have hp1 : ∑ x,p x=1 := by
    simp only [hν]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,prodMass_total _ (hQ1 _),mul_one,hw1]
  have ha : 0 ≤ slowLeakBudgetPolynomial d (1/τ) := by
    unfold slowLeakBudgetPolynomial
    positivity
  apply observation_cost_weaken_73 p d τ _ (slow_leak_polynomial_wyner_leaf p hp0 hp1 d hd τ ht ht1)
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_left
    (add_le_add (le_refl 1) (wynerGen_le_log_mixture_card p M w Q hw0 hw1 hQ0 hQ1 hν)) ha

/-- The density-dominated transfer at actual tree risk. This is compositional:
a source bound on the reference law is an input, not a definition of a rule. -/
theorem dominated_read_tree_observation_cost (p q : (I → A) → ℝ)
    (d n : ℕ) (R δ : ℝ) (hR : 0 ≤ R) (hdom : ∀ x,p x ≤ R*q x)
    (hQ : ObservationCostAt q d δ n) :
    ObservationCostAt p d (R*δ) n := by
  intro f hb hd
  obtain ⟨r,hr,herr⟩ := hQ f hb hd
  refine ⟨r,hr,?_⟩
  rw [treeLoss_eq_original_mse] at herr ⊢
  calc
    _ ≤ ∑ x,(R*q x)*(f x-evalRead (fun i x => x i) x r)^2 :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hdom x) (sq_nonneg _)
    _ = R*(∑ x,q x*(f x-evalRead (fun i x => x i) x r)^2) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ R*δ := mul_le_mul_of_nonneg_left herr hR

end
end Nightfall.GEv6
