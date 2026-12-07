import GEMixIndependentScheduler
import GEMixDecodedReadTree
import GEMixPinchedEffect
import GEMixReductionMSE

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery
open Classical
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype W]

/-- At a budget q, approximate every compressed one-query sign effect under
the same sign law. This is the operational (pre-minimization) Cost₁ predicate. -/
def oneQuerySignRiskAt (law : (ι → Bool) → ℝ) (η : ℝ) (q : ℕ) : Prop :=
  ∀ (pw : ι → ℝ), (∀ a, 0 ≤ pw a) → ∑ a, pw a = 1 →
  ∀ (M : ι → ι → ℂ), IsEffect M →
    ∃ t : ReadTree ι Bool, Fits q t ∧
      ∑ z, law z * (accept (gram pw M) (fun a => zr (z a)) - evaluateSignTree z t)^2 ≤ η

theorem actual_coset_sign_reduction (ℓ : ι → V) (pw : ι → ℝ)
    (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a, pw a = 1)
    (R : Finset V) (hR : ∀ v, 0 < pushV ℓ pw v → v ∈ insert (0 : V) R)
    (η η' : ℝ) (hη : 0 < η) :
    ∃ S : Finset ι, LinearIndepOn (ZMod 2) ℓ (S : Set ι) ∧
      S.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ℓ)) ∧
      (S.card : ℝ) ≤ Real.log (R.card + 1) / (2 * η * Real.log 2) ∧
      ∀ (Kh : ι → ι → ℂ), IsEffect Kh →
      ∀ (p : W → ℝ), (∀ w, 0 ≤ p w) → ∑ w, p w = 1 →
      ∀ (σ : W → ι → ℝ), (∀ w a, σ w a * σ w a = 1) →
      ∀ q, oneQuerySignRiskAt (decodedSignLaw ℓ S p σ) η' q →
      ∃ r : ReadTree ι Bool, Fits (S.card + 2*q) r ∧
        mse ℓ pw Kh p σ
          (fun w s => evaluateSignTree (fun i => decide (coord ℓ (σ w) s i = 1)) r) ≤ η + η' := by
  obtain ⟨S, _, hlin, hrank, hcost, hvar⟩ :=
    stage1_with_independent_labels ℓ pw hpw hpw1 η hη
  have hpushed : ∑ v, pushV ℓ pw v = 1 := (pushV_total ℓ pw).trans hpw1
  have hlog := hcost.trans (read_cap_label_count (pushV ℓ pw) (pushV_nonneg ℓ pw hpw)
    hpushed R hR η hη)
  refine ⟨S, hlin, hrank, hlog, ?_⟩
  intro Kh hK p hp hp1 σ hσ q hq
  have hκ (x : ι → Bool) : ∀ a, kap ℓ S x a * kap ℓ S x a = 1 := by
    intro a
    rcases kap_pm ℓ S x a with h | h <;> rw [h] <;> norm_num
  have htree (x : ι → Bool) :
      ∃ t : ReadTree ι Bool, Fits q t ∧ ∑ z,
        decodedSignLaw ℓ S p σ z *
          (decodedAcceptance ℓ S pw Kh x z - evaluateSignTree z t)^2 ≤ η' := by
    obtain ⟨t, ht, hErr⟩ := hq pw hpw hpw1
      (pinchPhase (clsOf ℓ S) (kap ℓ S x) Kh)
      (pinched_phase_is_effect (clsOf ℓ S) (kap ℓ S x) (hκ x) Kh hK)
    refine ⟨t, ht, ?_⟩
    simpa only [pinched_stage_two_acceptance, decodedAcceptance] using hErr
  choose t hdepth hrisk using htree
  obtain ⟨r, hr, hread⟩ := composed_decoded_tree ℓ S q t hdepth S.toList
    (by intro i; simp) (by simp)
  refine ⟨r, hr, ?_⟩
  have he := actual_decoded_reduction_mse ℓ S pw Kh p hp hp1 σ hσ
    (independent_labels_have_nonzero_sum ℓ S hlin) η η'
    (fun w => hvar Kh hK (σ w) (hσ w))
    (fun x z => evaluateSignTree z (t x)) hrisk
  have hgame : (fun w s => evaluateSignTree (fun i => decide (coord ℓ (σ w) s i = 1)) r) =
      (fun w s => evaluateSignTree (Zdec ℓ S (σ w)) (t (Xread ℓ S (σ w) s))) := by
    funext w s
    exact hread (σ w) (hσ w) s
  rw [hgame]
  exact he

end
end Nightfall.GEv6.Mix
