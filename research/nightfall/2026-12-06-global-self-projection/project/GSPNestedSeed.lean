import GSPFinitePolicy
import GSPConditional
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace Nightfall.GSP.Information
open scoped BigOperators
open Nightfall.GEv6

noncomputable section
variable {T : Type} [Fintype T]

def labelConditionalEntropy {Y Z : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (y : T→Y) (z : T→Z) (p : T→ℝ) : ℝ :=
  ∑ a,sliceMass y p a*entropy (sliceMass z (conditionalMass y p a))

theorem labelConditional_diff {Y Z : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (y : T→Y) (z : T→Z) (p : T→ℝ)
    (hp : ∀ x,0≤p x) (f : Z→Y) (hf : y=f∘z) :
    labelConditionalEntropy y z p=entropy (sliceMass z p)-entropy (sliceMass y p) := by
  rw [hf]
  exact conditional_label_entropy z f p hp

def toFirst {Z : ℕ→Type} (f : ∀ j,Z (j+1)→Z j) :
    (j : ℕ)→Z j→Z 0
  | 0 => id
  | j+1 => toFirst f j ∘ f j

theorem nested_first {Z : ℕ→Type} (z : ∀ j,T→Z j)
    (f : ∀ j,Z (j+1)→Z j) (h : ∀ j,z j=f j∘z (j+1)) :
    ∀ j,z 0=toFirst f j∘z j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ih,toFirst,←Function.comp_assoc,←h j]

/-- Literal nested-interface entropy chain rule, with each adjacent
increment charged exactly once. No assumption of independent copies. -/
theorem nested_interface_entropy {Z : ℕ→Type}
    [∀ j,Fintype (Z j)] [∀ j,DecidableEq (Z j)]
    (z : ∀ j,T→Z j) (f : ∀ j,Z (j+1)→Z j)
    (h : ∀ j,z j=f j∘z (j+1)) (p : T→ℝ) (hp : ∀ x,0≤p x)
    (m : ℕ) :
    labelConditionalEntropy (z 0) (z m) p=
      ∑ j∈Finset.range m,labelConditionalEntropy (z j) (z (j+1)) p := by
  rw [labelConditional_diff _ _ _ hp _ (nested_first z f h m)]
  have he (j : ℕ) : labelConditionalEntropy (z j) (z (j+1)) p=
      entropy (sliceMass (z (j+1)) p)-entropy (sliceMass (z j) p) :=
    labelConditional_diff _ _ _ hp _ (h j)
  simp_rw [he]
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,←ih]; ring

end
end Nightfall.GSP.Information

namespace Nightfall.GSP.Activation
open scoped BigOperators
open MeasureTheory
noncomputable section

/-- Push an arbitrary independent seed probability law to the finite
policy-table space. Every real-valued table statistic (including
posterior entropy or guessing success) has exactly the same average. -/
theorem finite_table_seed_average {R : Type} [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] (τ : ℕ)
    (π : R→List F→Action)
    [MeasurableSpace (PolicyTable τ)] [MeasurableSingletonClass (PolicyTable τ)]
    (hT : Measurable (fun r=>restrictPolicy τ (π r))) :
    ∃ w : PolicyTable τ→ℝ,
      (∀ t,0≤w t) ∧ (∑ t,w t=1) ∧
      (∀ g : PolicyTable τ→ℝ,
        (∫ r,g (restrictPolicy τ (π r)) ∂μ)=∑ t,w t*g t) := by
  classical
  let T : R→PolicyTable τ := fun r=>restrictPolicy τ (π r)
  let ν := Measure.map T μ
  letI : IsProbabilityMeasure ν := ⟨by
    change Measure.map T μ Set.univ=1
    rw [Measure.map_apply hT MeasurableSet.univ]
    simp⟩
  let w : PolicyTable τ→ℝ := fun t=>ν.real {t}
  have hnorm : ∑ t,w t=1 := by
    have he := integral_fintype (μ:=ν) (f:=fun _ : PolicyTable τ=>(1:ℝ))
      Integrable.of_finite
    simpa [w,measureReal_def] using he.symm
  refine ⟨w,fun t=>by positivity,hnorm,?_⟩
  intro g
  have hg : Integrable g ν := Integrable.of_finite
  calc
    _ = ∫ t,g t ∂ν :=
      (integral_map hT.aemeasurable hg.aestronglyMeasurable).symm
    _ = _ := by rw [integral_fintype hg]; simp [w,smul_eq_mul]

end
end Nightfall.GSP.Activation
