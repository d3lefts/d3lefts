import GESlowLeakWynerPolynomial
import GESlowLeakActualGeneratorBudget

namespace Nightfall.GEv6
open Finset Nightfall.Route1Polylog
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

theorem fits_weaken_73 (r : ReadTree I A) :
    ∀ {n m : ℕ}, n ≤ m → Fits n r → Fits m r := by
  induction r with
  | stop => intro n m h hr; cases m <;> trivial
  | read i next ih =>
    intro n m h hr
    cases n with
    | zero => exact False.elim hr
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        change ∀ a, Fits n (next a) at hr
        change ∀ a, Fits m (next a)
        exact fun a => ih a (Nat.le_of_succ_le_succ h) (hr a)

theorem observation_cost_weaken_73 (p : (I → A) → ℝ) (d : ℕ) (τ : ℝ)
    {n m : ℕ} (h : n ≤ m) (hn : ObservationCostAt p d τ n) :
    ObservationCostAt p d τ m := by
  intro f hf hd
  obtain ⟨r,hr,hl⟩ := hn f hf hd
  exact ⟨r,fits_weaken_73 r h hr,hl⟩

/-- The manuscript's target-blind Wyner leaf is sound at its actual
optimized charge, with the explicitly polynomial choice of prefactor. -/
theorem slow_leak_polynomial_wyner_leaf [Nonempty A]
    (p : (I → A) → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ObservationCostAt p d τ ⌈slowLeakBudgetPolynomial d (1/τ) * (1+wynerGen p)⌉₊ := by
  have hCW : 0 ≤ wynerGen p := by
    rw [← wynerCI_eq_wynerGen]
    exact le_csInf (wynerSet_nonempty p hp0 hp1) (finite_wyner_cost_nonnegative p)
  have hm := mul_le_mul_of_nonneg_right (slow_leak_prefactor_polynomial d hd τ hτ hτ1)
    (show 0 ≤ 1+wynerGen p by linarith)
  exact observation_cost_weaken_73 p d τ (Nat.ceil_mono hm)
    (slow_leak_literal_wyner_depth p hp0 hp1 d hd τ hτ hτ1 _ hCW le_rfl)

end
end Nightfall.GEv6
