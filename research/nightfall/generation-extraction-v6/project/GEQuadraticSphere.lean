import Mathlib

namespace Nightfall.GEv6.FullRank

/-! Coercive quadratic-energy levels are compact. The proof explicitly
takes a positive minimum over the ordinary norm sphere, so no compactness
of a trace-normalized set is assumed. -/
theorem quadratic_level_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (q : E → ℝ) (hq : Continuous q)
    (hp : ∀ x, x ≠ 0 → 0 < q x)
    (hh : ∀ (r : ℝ) x, q (r • x) = r^2 * q x) :
    IsCompact {x : E | q x = 1} := by
  have h0 : q 0 = 0 := by simpa using hh 0 (0 : E)
  have hscale (x : E) (hx : q x = 1) :
      ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    have hn : ‖x‖ ≠ 0 := by
      intro hz
      have he : x = 0 := norm_eq_zero.mp hz
      rw [he,h0] at hx
      norm_num at hx
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  by_cases h : ({x : E | q x = 1} : Set E).Nonempty
  · obtain ⟨x,hx⟩ := h
    have hs : (Metric.sphere (0 : E) 1).Nonempty := ⟨_,hscale x hx⟩
    obtain ⟨z,hz,hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hs hq.continuousOn
    have hz0 : z ≠ 0 := by
      intro he
      simp [he] at hz
    have hqz := hp z hz0
    refine (isCompact_closedBall (0 : E) (Real.sqrt (1/q z))).of_isClosed_subset
      (isClosed_eq hq continuous_const) ?_
    intro y hy
    have hh' : q y = 1 := hy
    have hn : ‖y‖ ≠ 0 := by
      intro hn
      rw [norm_eq_zero.mp hn,h0] at hh'
      norm_num at hh'
    have hb : q z ≤ q (‖y‖⁻¹ • y) := hmin (hscale y hh')
    rw [hh,hh',mul_one] at hb
    have hsquare : q z * ‖y‖^2 ≤ 1 := by
      calc
        _ ≤ (‖y‖⁻¹)^2 * ‖y‖^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
        _ = 1 := by field_simp
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hqz).2
    linarith [mul_comm (q z) (‖y‖^2)]
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact isCompact_empty

theorem continuous_compact_strict_uniform {X : Type*} [TopologicalSpace X]
    (S : Set X) (hS : IsCompact S) (f : X → ℝ) (hf : Continuous f)
    (h : ∀ x ∈ S, f x < 1) :
    ∃ m : ℝ, m < 1 ∧ ∀ x ∈ S, f x ≤ m := by
  by_cases he : S.Nonempty
  · obtain ⟨x,hx,hm⟩ := hS.exists_isMaxOn he hf.continuousOn
    exact ⟨f x,h x hx,fun y hy => hm hy⟩
  · exact ⟨0,zero_lt_one,fun x hx => False.elim (he ⟨x,hx⟩)⟩

end Nightfall.GEv6.FullRank
