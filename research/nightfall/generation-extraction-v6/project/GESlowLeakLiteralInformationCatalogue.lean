import GESlowLeakLowerCatalogue
import GESlowLeakRestrictionClosure

namespace Nightfall.GEv6
open Finset Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nonempty A]

/-- The literal information-rate rule ranges over every finite generating
latent, including non-product latents, not only the chosen upper certificate. -/
inductive LiteralInformationRate (p : (I → A) → ℝ) (d : ℕ) (τ : ℝ) : ℕ → Prop
  | zero : LiteralInformationRate p d τ 0
  | witness {T : Type} [Fintype T] (w : T → ℝ) (Q : T → (I → A) → ℝ)
      (u : T → ℝ) (f : (I → A) → ℝ) (η : ℝ) (k : ℕ) :
      (∀ t,0 ≤ w t) → (∑ t,w t=1) →
      (∀ t x,0 ≤ Q t x) → (∀ t,∑ x,Q t x=1) →
      p=mixture w Q →
      (∀ t,0 ≤ u t) → (∀ t,u t≤1) → (∀ x,0 ≤ f x ∧ f x≤1) →
      HasProdDegreeLE f d → 0 ≤ η →
      (∑ t,∑ x,w t*Q t x*(u t-f x)^2) ≤ η →
      actualInformationWitness w Q
        ((∑ t,w t*u t^2-(∑ t,w t*u t)^2)-(Real.sqrt τ+Real.sqrt η)^2) k →
      LiteralInformationRate p d τ k

theorem literal_information_rate_sound (p : (I → A) → ℝ) (d : ℕ) (τ : ℝ)
    (hτ : 0 ≤ τ) (n k : ℕ) (hn : ObservationCostAt p d τ n)
    (hk : LiteralInformationRate p d τ k) : k ≤ n := by
  cases hk with
  | zero => exact Nat.zero_le n
  | witness w Q u f η k hw0 hw1 hQ0 hQ1 hp hu0 hu1 hb hd hη hf hR =>
    rw [hp] at hn
    exact canonical_witness_le_observation_cost d n k τ η _ hτ hη
      w Q hw0 hw1 hQ0 hQ1 u hu0 hu1 f hb hd hf (by linarith) hn hR

/-- The largest lower admission exists on the actual source when the
other two cited lower mechanisms are sound. Neither their monotonicity nor
their ability to attain an optimum is required. -/
theorem literal_information_catalogue_maximum (p : (I → A) → ℝ)
    (d : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) (hn : ObservationCostAt p d τ n)
    (other : Set ℕ) (ho : ∀ k ∈ other,k ≤ n) :
    ∃ k, IsGreatest ({j | LiteralInformationRate p d τ j} ∪ other) k ∧ k ≤ n := by
  classical
  let S := {j | LiteralInformationRate p d τ j} ∪ other
  let F := (range (n+1)).filter fun j => j ∈ S
  have h0 : 0 ∈ S := Or.inl (.zero)
  have hF : F.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ n),h0⟩⟩
  have hmem := mem_filter.mp (max'_mem F hF)
  refine ⟨F.max' hF,⟨hmem.2,?_⟩,(Nat.lt_succ_iff.mp (mem_range.mp hmem.1))⟩
  intro j hj
  have hjn : j ≤ n := hj.elim (literal_information_rate_sound p d τ hτ n j hn) (ho j)
  exact le_max' F j (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hjn),hj⟩)

end
end Nightfall.GEv6
