import AnnularAdaptiveConstruction
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FunProp

/-! Continuity at the apparent 0/0 singularity in Paper III (4),
proved on the full nonnegative magnitude domain. -/
namespace Nightfall.AnnularAdaptiveConstruction

noncomputable def extendedRatio (p : ℝ × ℝ) : ℝ := p.1^2 / max |p.1| |p.2|

theorem extendedRatio_bounds (p : ℝ × ℝ) : 0 ≤ extendedRatio p ∧ extendedRatio p ≤ |p.1| := by
  unfold extendedRatio
  have hmax : 0 ≤ max |p.1| |p.2| := (abs_nonneg _).trans (le_max_left _ _)
  constructor
  · positivity
  · by_cases hz : max |p.1| |p.2| = 0
    · simp [hz]
    · apply (div_le_iff₀ (lt_of_le_of_ne hmax (Ne.symm hz))).2
      calc
        p.1^2 = |p.1| * |p.1| := by rw [← pow_two, sq_abs]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)

theorem continuous_extendedRatio : Continuous extendedRatio := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : max |p.1| |p.2| = 0
  · have h1 : p.1 = 0 := abs_eq_zero.mp (le_antisymm (h ▸ le_max_left |p.1| |p.2|) (abs_nonneg _))
    have h2 : p.2 = 0 := abs_eq_zero.mp (le_antisymm (h ▸ le_max_right |p.1| |p.2|) (abs_nonneg _))
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro q hq
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, h1, h2, sub_zero, sub_zero] at hq
    have hq' := lt_of_le_of_lt (le_max_left |q.1| |q.2|) hq
    have hp : extendedRatio p = 0 := by simp [extendedRatio, h1]
    rw [Real.dist_eq, hp, sub_zero, abs_of_nonneg (extendedRatio_bounds q).1]
    exact lt_of_le_of_lt (extendedRatio_bounds q).2 hq'
  · have hn : Continuous (fun q : ℝ × ℝ => q.1^2) := by fun_prop
    have hd : Continuous (fun q : ℝ × ℝ => max |q.1| |q.2|) := by fun_prop
    exact hn.continuousAt.div hd.continuousAt h

theorem rowRatio_continuous_nonnegative :
    ContinuousOn (fun p : ℝ × ℝ => rowRatio p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  apply continuous_extendedRatio.continuousOn.congr
  intro p hp
  change 0 ≤ p.1 ∧ 0 ≤ p.2 at hp
  simp [extendedRatio, rowRatio, abs_of_nonneg hp.1, abs_of_nonneg hp.2]

/-- The coefficient functions of (4) are continuous in the original
nonnegative coordinate magnitudes, including the diagonal case i=j. -/
noncomputable def rowCoeff {n : ℕ} (R : ℝ) (i j : Fin n) (m : Fin n → ℝ) : ℝ :=
  if i=j then 1 else scale n R * rowRatio (m i) (m j) * weight j

theorem rowCoeff_continuous {n : ℕ} (R : ℝ) (i j : Fin n) :
    ContinuousOn (rowCoeff R i j) {m : Fin n → ℝ | ∀ k, 0 ≤ m k} := by
  classical
  by_cases he : i=j
  · subst j
    unfold rowCoeff
    simp only [if_pos rfl]
    exact continuousOn_const
  · unfold rowCoeff
    simp only [if_neg he]
    have hm : Continuous (fun m : Fin n → ℝ => (m i,m j)) := by fun_prop
    have hr := rowRatio_continuous_nonnegative.comp hm.continuousOn
      (show Set.MapsTo (fun m : Fin n → ℝ => (m i,m j)) {m | ∀ k, 0 ≤ m k}
        {p | 0 ≤ p.1 ∧ 0 ≤ p.2} from fun m hm => ⟨hm i, hm j⟩)
    exact (continuousOn_const.mul hr).mul continuousOn_const

#print axioms continuous_extendedRatio
#print axioms rowRatio_continuous_nonnegative
#print axioms rowCoeff_continuous
end Nightfall.AnnularAdaptiveConstruction
