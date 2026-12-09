import GESlowLeakRepresentationRule
import GESlowLeakProductCatalogue

namespace Nightfall.GEv6
open Finset Nightfall.ProductSpace.Transfer Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A J B : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B] [Nonempty B]

/-- Source-supported block decoding after a density-dominated mixture.
The explicit rate is polynomial in R/τ, as in the cited source proof.
In particular this does not assert a uniformly linear dependence on R. -/
theorem dominated_block_product_observation_cost
    (p : (I → A) → ℝ) (ν Q : (J → B) → ℝ) (enc : (J → B) → I → A)
    (hν : ∀ y,0≤ν y) (hp : ∀ x,p x=sliceMass enc ν x)
    (R τ : ℝ) (hR : 1≤R) (hτ : 0<τ) (hτ1 : τ≤1)
    (hdom : ∀ y,ν y≤R*Q y)
    (b r d M : ℕ) (hd : 1≤b*d)
    (degree : ∀ f : (I → A) → ℝ, HasProdDegreeLE f d → HasProdDegreeLE (f ∘ enc) (b*d))
    (rec : J → RecoveryTree I A B) (hrecFit : ∀ j,recoveryFits r (rec j))
    (hrec : ∀ y,0<ν y → ∀ j,recoveryEval (enc y) (rec j)=y j)
    (w : Fin M → ℝ) (P : Fin M → J → B → ℝ)
    (hw0 : ∀ θ,0≤w θ) (hw1 : ∑ θ,w θ=1)
    (hP0 : ∀ θ j a,0≤P θ j a) (hP1 : ∀ θ j,∑ a,P θ j a=1)
    (hQ : ∀ y,Q y=∑ θ,w θ*prodMass (P θ) y) :
    ObservationCostAt p d τ
      (r*⌈slowLeakBudgetPolynomial (b*d) (1/(τ/R))*(1+Real.log (M:ℝ))⌉₊) := by
  have hR0 : 0<R := by linarith
  let δ := τ/R
  have hδ : 0<δ := div_pos hτ hR0
  have hδ1 : δ≤1 := (div_le_iff₀ hR0).2 (by linarith)
  have hbound := product_mixture_rule_observation_cost Q (b*d) M δ hd hδ hδ1
    w P hw0 hw1 hP0 hP1 hQ
  have htrans := dominated_read_tree_observation_cost ν Q (b*d) _ R δ hR0.le hdom hbound
  have hδR : R*δ=τ := by dsimp [δ]; field_simp
  rw [hδR] at htrans
  simp only [Nat.cast_mul,δ] at htrans
  exact representation_rule_observation_cost p ν enc hν hp b r d _ τ
    degree rec hrecFit hrec htrans

end
end Nightfall.GEv6
