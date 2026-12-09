import GESlowLeakObservationCost

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Select the entire set of paid reads before observing the input.
The tail inequality is deterministic and uses no posterior regularity. -/
theorem quadratic_static_threshold (g : I → ℝ) (M η : ℝ)
    (hM : 0 < M) (hη : 0 < η) (hg : ∀ i, 0 ≤ g i) (hbudget : ∑ i,g i ≤ M) :
    ∃ U : Finset I, U.card ≤ ⌈M^2/η⌉₊ ∧
      (∑ i ∈ univ \ U, (g i)^2) ≤ η := by
  let t := η/M
  have ht : 0 < t := div_pos hη hM
  let U : Finset I := univ.filter (fun i => t < g i)
  have cap (V : Finset I) : (∑ i ∈ V,g i) ≤ M :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ V) (fun i _ _ => hg i)).trans hbudget
  have hc : (U.card : ℝ)*t ≤ M := by
    calc
      _ = ∑ _i ∈ U,t := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ U,g i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ M := cap U
  have hct : (U.card : ℝ) ≤ M^2/η := by
    have h := (le_div_iff₀ ht).mpr hc
    exact h.trans (by
      dsimp [t]
      calc
        M / (η / M) = M * M / η := by field_simp
        _ = M ^ 2 / η := by rw [pow_two]
        _ ≤ _ := le_rfl)
  have hcard : U.card ≤ ⌈M^2/η⌉₊ := by
    exact_mod_cast (hct.trans (Nat.le_ceil (M^2/η)))
  refine ⟨U,hcard,?_⟩
  calc
    _ ≤ ∑ i ∈ univ \ U,t*g i := by
      apply sum_le_sum
      intro i hi
      have hgi : g i ≤ t := le_of_not_gt fun hh => (mem_sdiff.mp hi).2
        (mem_filter.mpr ⟨mem_univ i,hh⟩)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hgi (hg i)
    _ = t*(∑ i ∈ univ \ U,g i) := (mul_sum ..).symm
    _ ≤ t*M := mul_le_mul_of_nonneg_left (cap _) ht.le
    _ = η := by dsimp [t]; field_simp

end
end Nightfall.GEv6
