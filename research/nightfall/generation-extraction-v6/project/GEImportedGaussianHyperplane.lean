/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
public import GEImportedGaussianSheppard

/-! NIGHTFALL port: the direct hyperplane event only; the cut-relaxation machinery is not needed. -/
public section
open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace Interval

namespace Cslib.Algorithms.Lean.MaxCut

variable {ι V F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- Random-hyperplane rounding: vertex `i` goes on side `true` when `⟪v i, r⟫ ≥ 0`, so the cut is
`S = {i | v i · r ≥ 0}` of [GoemansWilliamson1995, Section 2]. -/
@[expose] noncomputable def hyperplaneSide (v : V → F) (r : F) (i : V) : Bool :=
  decide (0 ≤ ⟪v i, r⟫)

theorem hyperplaneSide_ne_iff (v : V → F) (r : F) (i j : V) :
    hyperplaneSide v r i ≠ hyperplaneSide v r j ↔ (0 : ℝ) ∈ Ι ⟪v i, r⟫ ⟪v j, r⟫ := by
  simp only [hyperplaneSide, ne_eq, decide_eq_decide, mem_uIoc]
  by_cases hi : 0 ≤ ⟪v i, r⟫ <;> by_cases hj : 0 ≤ ⟪v j, r⟫ <;>
    simp [hi, hj, not_lt_of_ge, lt_of_not_ge]

omit [InnerProductSpace ℝ F] in
variable [MeasurableSpace F] [BorelSpace F]

/-- The hyperplane side `hyperplaneSide v r i` is a measurable function of `r`. -/
theorem measurable_hyperplaneSide (v : V → F) (i : V) :
    Measurable (fun r : F => hyperplaneSide v r i) := by
  have heq : (fun r : F => hyperplaneSide v r i) = fun r => if 0 ≤ ⟪v i, r⟫ then true else false :=
    funext fun _ => by simp [hyperplaneSide]
  exact heq ▸ Measurable.ite (measurableSet_le measurable_const (by fun_prop))
    measurable_const measurable_const

/-- The event that the hyperplane orthogonal to `r` separates two vertices is measurable. -/
theorem measurableSet_hyperplaneSide_ne (v : V → F) (i j : V) :
    MeasurableSet {r : F | hyperplaneSide v r i ≠ hyperplaneSide v r j} := by
  simp only [hyperplaneSide_ne_iff]
  exact measurableSet_setOf_mem_uIoc (by fun_prop) (by fun_prop) 0

/-- The event that the hyperplane orthogonal to `r` puts two vertices on the same side is
measurable. -/
theorem measurableSet_hyperplaneSide_eq (v : V → F) (i j : V) :
    MeasurableSet {r : F | hyperplaneSide v r i = hyperplaneSide v r j} := by
  simpa only [ne_eq, Set.compl_ofPred, not_not] using (measurableSet_hyperplaneSide_ne v i j).compl

omit [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [BorelSpace F] in
/-- An `if-then-else` indicator with constant value `c` on a measurable predicate is integrable
under any finite measure. -/
theorem integrable_ite_const (μ : Measure F) [IsFiniteMeasure μ]
    {p : F → Prop} [DecidablePred p] (hp : MeasurableSet {r | p r}) (c : ℝ) :
    Integrable (fun r => if p r then c else 0) μ :=
  (show (fun r => if p r then c else 0) = {r | p r}.indicator fun _ => c from
    funext fun _ => by simp only [indicator, mem_ofPred_eq]) ▸
    (integrable_const (μ := μ) c).indicator hp
variable [FiniteDimensional ℝ F]
theorem integral_hyperplaneSide_ne {v : V → F} (hv : ∀ k, ‖v k‖ = 1) (i j : V) :
    ∫ r : F, (if hyperplaneSide v r i ≠ hyperplaneSide v r j then (1 : ℝ) else 0) ∂stdGaussian F =
      arccos ⟪v i, v j⟫ / π := by
  let S := {r : F | hyperplaneSide v r i ≠ hyperplaneSide v r j}
  have hs : MeasurableSet S := measurableSet_hyperplaneSide_ne v i j
  have he : (fun r : F => if hyperplaneSide v r i ≠ hyperplaneSide v r j then (1:ℝ) else 0) =
      S.indicator (fun _ => 1) := by
    funext r
    simp [S,Set.indicator]
  rw [he,integral_indicator_const _ hs]
  simp only [smul_eq_mul,mul_one,S,hyperplaneSide_ne_iff]
  exact measureReal_stdGaussian_zero_mem_uIoc_eq_arccos (hv i) (hv j)

/-- Probability that two unit vectors fall on the same side of a standard Gaussian hyperplane. -/
theorem integral_hyperplaneSide_eq {v : V → F} (hv : ∀ k, ‖v k‖ = 1) (i j : V) :
    ∫ r : F, (if hyperplaneSide v r i = hyperplaneSide v r j then (1 : ℝ) else 0) ∂stdGaussian F =
      1 - arccos ⟪v i, v j⟫ / π := by
  have hcomp : (fun r : F => if hyperplaneSide v r i = hyperplaneSide v r j then (1 : ℝ) else 0) =
      fun r => 1 - if hyperplaneSide v r i ≠ hyperplaneSide v r j then (1 : ℝ) else 0 :=
    funext fun r => by by_cases h : hyperplaneSide v r i = hyperplaneSide v r j <;> simp [h]
  rw [hcomp, integral_sub (integrable_const 1)
    (integrable_ite_const (stdGaussian F) (measurableSet_hyperplaneSide_ne v i j) 1),
    integral_hyperplaneSide_ne hv i j]
  simp
end Cslib.Algorithms.Lean.MaxCut
