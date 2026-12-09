import GESlowLeakSeparatorComposedRate
import GESlowLeakRestrictionClosure

namespace Nightfall.GEv6
open Finset Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Simulation
open Nightfall.GEv6.Regroup Nightfall.GEv6.Het
noncomputable section
variable {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype A] [DecidableEq A] [Nonempty A]

/-- Target-blind L10 data: an actual separator law and the independent
positive-mass residual block laws. The cost does not refer to a target or to
the least depth of any observation tree. -/
def SeparatorCatalogueLeaf (s : ℕ) (p : (Fin s ⊕ I → A) → ℝ) (τ : ℝ) (n : ℕ)
    (J : Type) [Fintype J] [DecidableEq J] : Prop :=
  ∃ (w : (Fin s → A) → ℝ) (q : (Fin s → A) → (I → A) → ℝ)
    (blk : I → J) (k : ℕ),
    0 < τ ∧ (∀ z, 0 ≤ w z) ∧ (∑ z, w z = 1) ∧
    (∀ z y, p (Sum.elim z y) = w z * q z y) ∧
    (∀ j, (univ.filter (fun i => blk i = j)).card ≤ k) ∧
    (∀ z, 0 < w z → ProductAllowedH (blockLaw blk (q z))) ∧
    n = s + k * min (Fintype.card J)
      ⌈(4 * ((10 + 2 * Real.sqrt 2)^2 * (1 + Real.sqrt 3)^2)) / τ⌉₊

theorem separator_catalogue_leaf_sound (s : ℕ) (p : (Fin s ⊕ I → A) → ℝ)
    (τ : ℝ) (n : ℕ) (h : SeparatorCatalogueLeaf s p τ n J) :
    ObservationCostAt p 2 τ n := by
  obtain ⟨w,q,blk,k,hτ,hw0,hw1,hfac,hsize,hprod,rfl⟩ := h
  intro f hf hd
  have hb (x : Fin s ⊕ I → A) : |f x| ≤ 1 :=
    by rw [abs_of_nonneg (hf x).1]; exact (hf x).2
  simpa only [one_pow,mul_one] using
    (paid_separator_quadratic_observation s p w q hw0 hw1 hfac
      blk k hsize hprod f 1 τ zero_lt_one hτ hb hd)

/-- Adding the checked separator leaf preserves soundness of the combined
certificate closure, without changing the treatment of other imported rules. -/
theorem restriction_wyner_with_separator_sound (s : ℕ)
    (rest : ((Fin s ⊕ I → A) → ℝ) → ℝ → ℕ → Prop)
    (hs : ∀ p τ n, rest p τ n → ObservationCostAt p 2 τ n)
    {p : (Fin s ⊕ I → A) → ℝ} {τ : ℝ} {n : ℕ}
    (h : RestrictionWynerCertificate 2
      (fun p τ n => SeparatorCatalogueLeaf s p τ n J ∨ rest p τ n) p τ n) :
    ObservationCostAt p 2 τ n := by
  refine restriction_wyner_certificate_sound 2 (by omega) _ ?_ h
  intro p τ n hp
  exact hp.elim (separator_catalogue_leaf_sound s p τ n) (hs p τ n)

end
end Nightfall.GEv6
