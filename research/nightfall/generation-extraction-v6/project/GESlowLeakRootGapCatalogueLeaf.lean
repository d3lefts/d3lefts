import GESlowLeakStaticRootPolicy

namespace Nightfall.GEv6.HeatBath
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def rootGapCatalogueCharge (γ τ : ℝ) : ℕ :=
  ⌈(4*((10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2))/(γ^2*τ)⌉₊

/-- The empty cube has one input and no paid reads. This permits the
root-gap rule to cover all finite binary coordinate sets. -/
theorem root_gap_static_observation_all_dimensions
    (p : (I → Bool) → ℝ) (hp : ∀ x,0<p x) (hp1 : ∑ x,p x=1)
    (γ τ : ℝ) (hg : 0<γ) (hg1 : γ≤1) (hτ : 0<τ)
    (hgap : RootHeatBathGap p γ) :
    ObservationCostAt p 2 τ (rootGapCatalogueCharge γ τ) := by
  classical
  rcases isEmpty_or_nonempty I with hi|hi
  · letI := hi
    intro f _ _
    let x₀ : I → Bool := fun i => isEmptyElim i
    refine ⟨.stop (f x₀),by cases rootGapCatalogueCharge γ τ <;> trivial,?_⟩
    rw [treeLoss_eq_original_mse]
    have h (x : I → Bool) : f x=f x₀ := by
      apply congrArg f
      funext i
      exact isEmptyElim i
    change (∑ x,p x*(f x-f x₀)^2)≤τ
    simp only [h,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,sum_const_zero]
    exact hτ.le
  · letI := hi
    exact root_gap_static_quadratic_observation p hp hp1 γ τ hg hg1 hτ hgap

/-- Target-blind quantitative L11 entry. The paid policy uses only the
root gap; conditional-spin floors and influence-response bounds may be
provided by a source certificate but are not needed for this charge. -/
def RootGapCatalogueLeaf (p : (I → Bool) → ℝ) (τ : ℝ) (n : ℕ) : Prop :=
  (∀ x,0<p x) ∧ (∑ x,p x=1) ∧ 0<τ ∧
  ∃ γ : ℝ, 0<γ ∧ γ≤1 ∧ RootHeatBathGap p γ ∧ n=rootGapCatalogueCharge γ τ

theorem root_gap_catalogue_leaf_sound (p : (I → Bool) → ℝ) (τ : ℝ) (n : ℕ)
    (h : RootGapCatalogueLeaf p τ n) :
    ObservationCostAt p 2 τ n := by
  obtain ⟨hp,hp1,hτ,γ,hg,hg1,hgap,rfl⟩ := h
  exact root_gap_static_observation_all_dimensions p hp hp1 γ τ hg hg1 hτ hgap

end
end Nightfall.GEv6.HeatBath
