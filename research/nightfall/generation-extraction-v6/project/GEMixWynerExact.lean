import GEMixWynerBudget

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery Nightfall.Route1Polylog
open Classical
noncomputable section
variable {V ι W : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype W]

theorem decoded_sign_law_nonnegative (ℓ : ι → V) (S : Finset ι) (p : W → ℝ)
    (hp : ∀ w, 0 ≤ p w) (σ : W → ι → ℝ) (z : ι → Bool) :
    0 ≤ decodedSignLaw ℓ S p σ z := by
  unfold decodedSignLaw
  apply Finset.sum_nonneg
  intro w _
  split_ifs <;> first | exact hp _ | exact le_rfl

theorem decoded_sign_law_total (ℓ : ι → V) (S : Finset ι) (p : W → ℝ)
    (hp : ∑ w, p w = 1) (σ : W → ι → ℝ) :
    ∑ z, decodedSignLaw ℓ S p σ z = 1 := by
  unfold decodedSignLaw
  rw [Finset.sum_comm]
  simpa using hp

/-- First fix the paid extractor independently of the piece law, then apply
the polynomial Wyner simulator to its actual decoded-sign law. -/
theorem actual_wyner_coset_composition (ℓ : ι → V) (pw : ι → ℝ)
    (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a, pw a = 1)
    (R : Finset V) (hR : ∀ v, 0 < pushV ℓ pw v → v ∈ insert (0 : V) R)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ S : Finset ι, LinearIndepOn (ZMod 2) ℓ (S : Set ι) ∧
      S.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ℓ)) ∧
      (S.card : ℝ) ≤ Real.log (R.card + 1) / (2 * η * Real.log 2) ∧
      ∀ (Kh : ι → ι → ℂ), IsEffect Kh →
      ∀ (p : W → ℝ), (∀ w, 0 ≤ p w) → ∑ w, p w = 1 →
      ∀ (σ : W → ι → ℝ), (∀ w a, σ w a * σ w a = 1) →
      ∃ (q : ℕ) (r : ReadTree ι Bool),
        (q : ℝ) ≤ (4*(8:ℝ)^11*quadraticWynerC*2+2) *
          (1+wynerGen (decodedSignLaw ℓ S p σ))/η^23 ∧
        Fits (S.card + 2*q) r ∧
        mse ℓ pw Kh p σ
          (fun w s => evaluateSignTree (fun i => decide (coord ℓ (σ w) s i = 1)) r) ≤ 2*η := by
  obtain ⟨S, hi, hrank, hlog, h⟩ :=
    actual_coset_sign_reduction (W := W) ℓ pw hpw hpw1 R hR η η hη
  refine ⟨S, hi, hrank, hlog, ?_⟩
  intro Kh hKh p hp hp1 σ hσ
  obtain ⟨q, hq, hbudget⟩ := quadratic_wyner_polynomial_budget (decodedSignLaw ℓ S p σ)
    (decoded_sign_law_nonnegative ℓ S p hp σ) (decoded_sign_law_total ℓ S p hp1 σ) η hη hη1
  obtain ⟨r, hr, herr⟩ := h Kh hKh p hp hp1 σ hσ q hq
  exact ⟨q, r, hbudget, hr, by linarith⟩

end
end Nightfall.GEv6.Mix
