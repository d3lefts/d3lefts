import GESlowLeakRuleBindings
import GESlowLeakRestrictionRule

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nonempty A]

/-- Paid R0 trees with L1 leaves and explicit boundaries for imported rules.
The catalogue is structural: membership never mentions observation cost. -/
inductive RestrictionWynerCertificate (d : ℕ)
    (imported : ((I → A) → ℝ) → ℝ → ℕ → Prop) :
    ((I → A) → ℝ) → ℝ → ℕ → Prop
  | leaf (p : (I → A) → ℝ) (δ : ℝ) :
      (∀ x,0 ≤ p x) → (∑ x,p x=1) → 0 < δ → δ ≤ 1 →
      RestrictionWynerCertificate d imported p δ (wynerLeafCharge p d δ)
  | external (p : (I → A) → ℝ) (δ : ℝ) (q : ℕ) :
      imported p δ q → RestrictionWynerCertificate d imported p δ q
  | restrict (p : (I → A) → ℝ) (τ : ℝ) (j : I) (δ : A → ℝ) (q : A → ℕ) :
      (∀ x,0 ≤ p x) →
      (∑ a,sliceMass (fun x : I → A => x j) p a * δ a) ≤ τ →
      (∀ a, 0 < sliceMass (fun x : I → A => x j) p a →
        RestrictionWynerCertificate d imported
          (conditionalMass (fun x : I → A => x j) p a) (δ a) (q a)) →
      RestrictionWynerCertificate d imported p τ ((univ.sup q)+1)

theorem restriction_wyner_certificate_sound (d : ℕ) (hd : 1 ≤ d)
    (imported : ((I → A) → ℝ) → ℝ → ℕ → Prop)
    (hs : ∀ p δ q, imported p δ q → ObservationCostAt p d δ q)
    {p : (I → A) → ℝ} {τ : ℝ} {k : ℕ}
    (h : RestrictionWynerCertificate d imported p τ k) :
    ObservationCostAt p d τ k := by
  induction h with
  | leaf p δ hp0 hp1 hδ hδ1 =>
    exact slow_leak_polynomial_wyner_leaf p hp0 hp1 d hd δ hδ hδ1
  | external p δ q h => exact hs p δ q h
  | restrict p τ j δ q hp hδ _ ih =>
    refine restriction_rule_observation_cost p hp d (univ.sup q) j δ τ hδ ?_
    intro a ha
    exact observation_cost_weaken_73 _ d _ (n := q a) (m := univ.sup q)
      (Finset.le_sup (f := q) (mem_univ a)) (ih a ha)

theorem restriction_wyner_certificate_minimum (d : ℕ) (hd : 1 ≤ d)
    (imported : ((I → A) → ℝ) → ℝ → ℕ → Prop)
    (hs : ∀ p δ q, imported p δ q → ObservationCostAt p d δ q)
    (p : (I → A) → ℝ) (hp0 : ∀ x,0 ≤ p x) (hp1 : ∑ x,p x=1)
    (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ k, IsLeast {q | RestrictionWynerCertificate d imported p τ q} k ∧
      ObservationCostAt p d τ k ∧ k ≤ wynerLeafCharge p d τ := by
  classical
  let E : ∃ q, RestrictionWynerCertificate d imported p τ q :=
    ⟨_,.leaf p τ hp0 hp1 hτ hτ1⟩
  let k := Nat.find E
  have hk : RestrictionWynerCertificate d imported p τ k := Nat.find_spec E
  exact ⟨k,⟨hk,fun _ hq => Nat.find_min' E hq⟩,
    restriction_wyner_certificate_sound d hd imported hs hk,
    Nat.find_min' E (.leaf p τ hp0 hp1 hτ hτ1)⟩

end
end Nightfall.GEv6
