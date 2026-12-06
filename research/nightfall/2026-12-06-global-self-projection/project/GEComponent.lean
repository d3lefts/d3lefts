import GECommon

/-! Finite deterministic coarsening and the fixed-generator component split.
This is the entropy calculation before optimization over product generators. -/
namespace Nightfall.GEv6
open Finset Real
section Components
variable {X K : Type*} [Fintype X] [Fintype K] [DecidableEq K]

noncomputable def entropy (p : X → ℝ) : ℝ := ∑ x, negMulLog (p x)
noncomputable def sliceMass (c : X → K) (p : X → ℝ) (k : K) : ℝ :=
  ∑ x, if c x = k then p x else 0
noncomputable def conditionalMass (c : X → K) (p : X → ℝ) (k : K) (x : X) : ℝ :=
  (if c x = k then p x else 0) / sliceMass c p k

theorem slice_nonneg (c : X → K) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (k : K) :
    0 ≤ sliceMass c p k := by
  unfold sliceMass
  exact Finset.sum_nonneg fun x _ => by split <;> simp_all

theorem slice_zero_atom (c : X → K) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (k : K) (hk : sliceMass c p k = 0) (x : X) :
    (if c x = k then p x else 0) = 0 := by
  classical
  have h0 : ∀ y : X, 0 ≤ (if c y = k then p y else 0) := by
    intro y
    split <;> simp_all
  have hle : (if c x = k then p x else 0) ≤ sliceMass c p k := by
    unfold sliceMass
    exact Finset.single_le_sum (fun y _ => h0 y) (mem_univ x)
  rw [hk] at hle
  exact le_antisymm hle (h0 x)

theorem slice_times_conditional (c : X → K) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (k : K) (x : X) :
    sliceMass c p k * conditionalMass c p k x = (if c x = k then p x else 0) := by
  by_cases hk : sliceMass c p k = 0
  · rw [hk, zero_mul, slice_zero_atom c p hp k hk x]
  · unfold conditionalMass
    field_simp

theorem conditional_total (c : X → K) (p : X → ℝ) (k : K)
    (hk : sliceMass c p k ≠ 0) :
    ∑ x, conditionalMass c p k x = 1 := by
  unfold conditionalMass
  rw [← Finset.sum_div]
  change sliceMass c p k / sliceMass c p k = 1
  exact div_self hk

/-- Shannon chain for a deterministic finite coarsening, including empty cells. -/
theorem entropy_coarsening (c : X → K) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    entropy p = entropy (sliceMass c p) +
      ∑ k, sliceMass c p k * entropy (conditionalMass c p k) := by
  classical
  have hrow (k : K) :
      (∑ x, negMulLog (if c x = k then p x else 0)) =
      negMulLog (sliceMass c p k) +
        sliceMass c p k * entropy (conditionalMass c p k) := by
    by_cases hk : sliceMass c p k = 0
    · simp only [slice_zero_atom c p hp k hk, hk, negMulLog_zero, zero_mul,
        zero_add, Finset.sum_const_zero]
    · simp only [← slice_times_conditional c p hp k, Real.negMulLog_mul]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, conditional_total c p k hk,
        one_mul, ← Finset.mul_sum]
      rfl
  have hsum :
      (∑ k : K, ∑ x : X, negMulLog (if c x = k then p x else 0)) = entropy p := by
    unfold entropy
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp only [apply_ite negMulLog, negMulLog_zero]
    simp
  rw [← hsum]
  change (∑ k : K, ∑ x : X, negMulLog (if c x = k then p x else 0)) =
    (∑ k : K, negMulLog (sliceMass c p k)) +
      ∑ k : K, sliceMass c p k * entropy (conditionalMass c p k)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => hrow k)

/-- The conditional expectations disintegrate any finite weighted sum. -/
theorem conditional_expectation_sum (c : X → K) (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) :
    (∑ k, sliceMass c p k * (∑ x, conditionalMass c p k x * f x)) =
      ∑ x, p x * f x := by
  classical
  simp only [Finset.mul_sum, ← mul_assoc, slice_times_conditional c p hp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul, zero_mul]
  simp

end Components

section Mixtures
variable {X T K : Type*} [Fintype X] [Fintype T] [Fintype K] [DecidableEq K]

noncomputable def mixture (w : T → ℝ) (Q : T → X → ℝ) : X → ℝ :=
  fun x => ∑ t, w t * Q t x

/-- The common component has the same law viewed from either end of the
joint distribution. This uses the actual zero-off-component support. -/
theorem common_component_law (cx : X → K) (ct : T → K) (w : T → ℝ)
    (Q : T → X → ℝ) (hQ : ∀ t, ∑ x, Q t x = 1)
    (hs : ∀ t x, w t * Q t x ≠ 0 → cx x = ct t) :
    sliceMass cx (mixture w Q) = sliceMass ct w := by
  classical
  funext k
  unfold sliceMass mixture
  have he (x : X) :
      (if cx x = k then ∑ t, w t * Q t x else 0) =
        ∑ t, if ct t = k then w t * Q t x else 0 := by
    by_cases hx : cx x = k
    · rw [if_pos hx]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : ct t = k
      · simp [ht]
      · rw [if_neg ht]
        by_contra hn
        exact ht ((hs t x hn).symm.trans hx)
    · rw [if_neg hx]
      symm
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : ct t = k
      · rw [if_pos ht]
        by_contra hn
        exact hx ((hs t x hn).trans ht)
      · simp [ht]
  rw [Finset.sum_congr rfl (fun x _ => he x), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : ct t = k
  · simp only [ht, if_true, ← Finset.mul_sum, hQ t, mul_one]
  · simp [ht]

/-- Exact posterior component mixture, including components of zero mass. -/
theorem conditional_component_mixture (cx : X → K) (ct : T → K) (w : T → ℝ)
    (Q : T → X → ℝ) (hQ : ∀ t, ∑ x, Q t x = 1)
    (hs : ∀ t x, w t * Q t x ≠ 0 → cx x = ct t) (k : K) :
    conditionalMass cx (mixture w Q) k =
      mixture (conditionalMass ct w k) Q := by
  classical
  funext x
  unfold conditionalMass mixture
  change (if cx x = k then ∑ t, w t * Q t x else 0) /
      sliceMass cx (mixture w Q) k =
      ∑ t, ((if ct t = k then w t else 0) / sliceMass ct w k) * Q t x
  rw [common_component_law cx ct w Q hQ hs]
  have he : (if cx x = k then ∑ t, w t * Q t x else 0) =
      ∑ t, (if ct t = k then w t else 0) * Q t x := by
    by_cases hx : cx x = k
    · rw [if_pos hx]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : ct t = k
      · simp [ht]
      · simp only [ht, if_false, zero_mul]
        by_contra hn
        exact ht ((hs t x hn).symm.trans hx)
    · rw [if_neg hx]
      symm
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : ct t = k
      · rw [if_pos ht]
        by_contra hn
        exact hx ((hs t x hn).trans ht)
      · simp [ht]
  rw [he, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Information of a specified generator, in entropy-difference form. -/
noncomputable def generatorInfo (w : T → ℝ) (Q : T → X → ℝ) : ℝ :=
  entropy (mixture w Q) - ∑ t, w t * entropy (Q t)

/-- Fixed-generator common-information bridge, in nats, for any finite
normalized mixture with a label determined on both sides of the support.
This proves the entropy decomposition; minimization over product generators
requires the separate component restriction/assembly lemma. -/
theorem fixed_generator_component_split (cx : X → K) (ct : T → K)
    (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hQ0 : ∀ t x, 0 ≤ Q t x)
    (hQ1 : ∀ t, ∑ x, Q t x = 1)
    (hs : ∀ t x, w t * Q t x ≠ 0 → cx x = ct t) :
    generatorInfo w Q = entropy (sliceMass ct w) +
      ∑ k, sliceMass ct w k * generatorInfo (conditionalMass ct w k) Q := by
  classical
  have hm : ∀ x, 0 ≤ mixture w Q x := fun x =>
    Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (hQ0 t x)
  have h := entropy_coarsening cx (mixture w Q) hm
  rw [common_component_law cx ct w Q hQ1 hs] at h
  have hcond : ∀ k, conditionalMass cx (mixture w Q) k =
      mixture (conditionalMass ct w k) Q :=
    conditional_component_mixture cx ct w Q hQ1 hs
  have hexp := conditional_expectation_sum ct w (fun t => entropy (Q t)) hw
  unfold generatorInfo
  rw [h]
  simp only [hcond, mul_sub, Finset.sum_sub_distrib, hexp]
  ring

end Mixtures
end Nightfall.GEv6
