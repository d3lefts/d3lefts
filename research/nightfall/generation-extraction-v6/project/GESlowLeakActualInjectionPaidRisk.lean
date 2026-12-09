import GESlowLeakActualInjectionComparison

namespace Nightfall.GEv6.InjectionLaw
open Finset Polynomial Nightfall.LocalMomentRisk Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Paid adaptive tree transfer under the actual laws, conditional
only on the scalar grid bound at the exact mixed-loss degree. -/
theorem actual_injection_iid_paid_risk (h : Fintype.card I ≤ Fintype.card A)
    (ha : 0 < Fintype.card A) (d q : ℕ) (r : ReadTree I A) (hr : Fits q r)
    (f : (I → A) → ℝ) (hf : HasProdDegreeLE f d) (hfb : ∀ x, f x ∈ Set.Icc 0 1)
    (hrb : ∀ x, evalRead (fun i (y : I → A) => y i) x r ∈ Set.Icc 0 1)
    (grid : ∀ P : Polynomial ℝ, P.natDegree ≤ max (2*d) (d+q)-1 →
      (0 ≤ P.eval 0 ∧ P.eval 0 ≤ 1) →
      (∀ s : ℕ, 0 < s → (0 ≤ P.eval ((s:ℝ)⁻¹) ∧ P.eval ((s:ℝ)⁻¹) ≤ 1)) →
      |P.eval ((Fintype.card A:ℝ)⁻¹)-P.eval 0| ≤
        Real.pi^2*((max (2*d) (d+q)-1:ℕ):ℝ)^3/(6*(Fintype.card A:ℝ))) :
    |expectation (fun (_ : I → A) => ((Fintype.card A : ℝ)^Fintype.card I)⁻¹)
        (fun x => (f x-evalRead (fun i (y : I → A) => y i) x r)^2) -
      expectation (injectionMass h) (fun x => (f x-evalRead (fun i (y : I → A) => y i) x r)^2)| ≤
        Real.pi^2*((max (2*d) (d+q)-1:ℕ):ℝ)^3/(6*(Fintype.card A:ℝ)) := by
  let p : I → A → ℝ := fun _ _ => (Fintype.card A:ℝ)⁻¹
  have hAp : 0 < (Fintype.card A:ℝ) := by exact_mod_cast ha
  have hp (i : I) : ∑ a, p i a = 1 := by
    simp [p,nsmul_eq_mul,hAp.ne']
  have hg := paid_tree_squared_loss_prod_degree p hp f d q hf r hr
  apply actual_injection_iid_test_comparison h ha _ grid _ hg
  intro x
  obtain ⟨hf0,hf1⟩ := hfb x
  obtain ⟨hr0,hr1⟩ := hrb x
  refine ⟨sq_nonneg _,?_⟩
  have hn1 : 0 ≤ 1-(f x-evalRead (fun i (y : I → A) => y i) x r) := by linarith
  have hp1 : 0 ≤ 1+(f x-evalRead (fun i (y : I → A) => y i) x r) := by linarith
  nlinarith [mul_nonneg hn1 hp1]

end
end Nightfall.GEv6.InjectionLaw
