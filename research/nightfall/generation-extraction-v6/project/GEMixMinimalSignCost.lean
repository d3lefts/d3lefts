import GEMixReductionExact

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery
open Classical
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem full_sign_readout_admits_cost (law : (ι → Bool) → ℝ) (η : ℝ)
    (hη : 0 ≤ η) : oneQuerySignRiskAt law η (Fintype.card ι) := by
  intro pw _ _ M _
  let g : (ι → Bool) → ℝ := fun z => accept (gram pw M) (fun a => zr (z a))
  let next : (ι → Bool) → ReadTree ι Bool := fun x => .stop (g x)
  let is : List ι := (Finset.univ : Finset ι).toList
  let r := collectStageOne next is (fun _ => false)
  refine ⟨r, ?_, ?_⟩
  · have h := collect_stage_one_fits next 0 (fun _ => True.intro) is (fun _ => false)
    simpa [r,is] using h
  have hh (z : ι → Bool) : evaluateSignTree z r = g z := by
    unfold r
    rw [collect_stage_one_evaluates]
    simp [is, next, evaluateSignTree]
  simp_rw [hh]
  change (∑ z, law z * (g z - g z)^2) ≤ η
  simp [hη]

def exactSignCost₁ (law : (ι → Bool) → ℝ) (η : ℝ) (hη : 0 ≤ η) : ℕ := by
  classical
  exact Nat.find ⟨Fintype.card ι, full_sign_readout_admits_cost law η hη⟩

theorem exactSignCost₁_admissible (law : (ι → Bool) → ℝ) (η : ℝ) (hη : 0 ≤ η) :
    oneQuerySignRiskAt law η (exactSignCost₁ law η hη) := by
  classical
  exact Nat.find_spec ⟨Fintype.card ι, full_sign_readout_admits_cost law η hη⟩

theorem exactSignCost₁_minimal (law : (ι → Bool) → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (q : ℕ) (hq : oneQuerySignRiskAt law η q) :
    exactSignCost₁ law η hη ≤ q := by
  classical
  exact Nat.find_min' ⟨Fintype.card ι, full_sign_readout_admits_cost law η hη⟩ hq

variable {V W : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  [Nonempty ι] [Fintype W]

theorem actual_coset_sign_reduction_minimal (ℓ : ι → V) (pw : ι → ℝ)
    (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a, pw a = 1)
    (R : Finset V) (hR : ∀ v, 0 < pushV ℓ pw v → v ∈ insert (0 : V) R)
    (η η' : ℝ) (hη : 0 < η) (hη' : 0 ≤ η') :
    ∃ S : Finset ι, LinearIndepOn (ZMod 2) ℓ (S : Set ι) ∧
      S.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ℓ)) ∧
      (S.card : ℝ) ≤ Real.log (R.card + 1) / (2 * η * Real.log 2) ∧
      ∀ (Kh : ι → ι → ℂ), IsEffect Kh →
      ∀ (p : W → ℝ), (∀ w, 0 ≤ p w) → ∑ w, p w = 1 →
      ∀ (σ : W → ι → ℝ), (∀ w a, σ w a * σ w a = 1) →
      ∃ r : ReadTree ι Bool, Fits (S.card + 2 * exactSignCost₁ (decodedSignLaw ℓ S p σ) η' hη') r ∧
        mse ℓ pw Kh p σ
          (fun w s => evaluateSignTree (fun i => decide (coord ℓ (σ w) s i = 1)) r) ≤ η + η' := by
  obtain ⟨S, hi, hrank, hlog, h⟩ := actual_coset_sign_reduction (W := W) ℓ pw hpw hpw1 R hR η η' hη
  refine ⟨S, hi, hrank, hlog, ?_⟩
  intro Kh hKh p hp hp1 σ hσ
  exact h Kh hKh p hp hp1 σ hσ _ (exactSignCost₁_admissible _ η' hη')

end
end Nightfall.GEv6.Mix
