import GSPassFailStatements
import GSCertify

/-! The pass/fail test for a phase state. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight
open MeasureTheory ProbabilityTheory

section Outcomes
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An outcome in `[0,1]` vanishes with probability at most one minus its mean. -/
theorem prob_zero_le {X : Ω → ℝ} (hm : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) : μ.real {ω | X ω = 0} ≤ 1 - ∫ ω, X ω ∂μ := by
  have hi : Integrable X μ := Integrable.of_mem_Icc 0 1 hm hb
  have h0 : 0 ≤ᵐ[μ] fun ω => 1 - X ω := by
    filter_upwards [hb] with ω hω
    exact sub_nonneg.mpr hω.2
  have h1 := mul_meas_ge_le_integral_of_nonneg h0 ((integrable_const _).sub hi) 1
  rw [integral_sub (integrable_const _) hi, one_mul] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  refine le_trans (measureReal_mono fun ω hω => ?_) h1
  have h2 : X ω = 0 := hω
  show (1 : ℝ) ≤ 1 - X ω
  rw [h2, sub_zero]

theorem integral_sum_of {α : Type*} (s : Finset α) (f : α → Ω → ℝ)
    (h : ∀ a, Integrable (f a) μ) : Integrable (fun ω => ∑ a ∈ s, f a ω) μ ∧
      ∫ ω, ∑ a ∈ s, f a ω ∂μ = ∑ a ∈ s, ∫ ω, f a ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨(h a).add ih.1, by rw [integral_add (h a) ih.1, ih.2]⟩

theorem prod_le_pow_of {α : Type*} (s : Finset α) (f : α → ℝ) {q : ℝ} (h0 : ∀ a, 0 ≤ f a)
    (h : ∀ a, f a ≤ q) : 0 ≤ ∏ a ∈ s, f a ∧ ∏ a ∈ s, f a ≤ q ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact ⟨mul_nonneg (h0 a) ih.1, mul_le_mul (h a) ih.2 ih.1 ((h0 a).trans (h a))⟩

/-- The mean of an outcome is the sum of its means over the picks. -/
theorem mean_of_picks {α : Type*} [Fintype α] {X : Ω → ℝ} {J : Ω → α} (hi : Integrable X μ)
    (hJ : ∀ a, MeasurableSet {ω | J ω = a}) :
    ∫ ω, X ω ∂μ = ∑ a, ∫ ω in {ω | J ω = a}, X ω ∂μ := by
  classical
  have h1 : ∀ ω, X ω = ∑ a, Set.indicator {ω | J ω = a} X ω := by
    intro ω
    rw [Finset.sum_eq_single (J ω)]
    · exact (Set.indicator_of_mem (s := {ω' | J ω' = J ω}) rfl X).symm
    · intro a _ ha
      exact Set.indicator_of_notMem (s := {ω' | J ω' = a}) (fun h => ha (Eq.symm h)) X
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc ∫ ω, X ω ∂μ = ∫ ω, ∑ a, Set.indicator {ω | J ω = a} X ω ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = ∑ a, ∫ ω, Set.indicator {ω | J ω = a} X ω ∂μ :=
        (integral_sum_of _ _ fun a => hi.indicator (hJ a)).2
    _ = _ := Finset.sum_congr rfl fun a _ => integral_indicator (hJ a)

/-- All `L` independent outcomes vanish with probability at most `(1 - q)^L`. -/
theorem all_zero_le {L : ℕ} {X : Fin L → Ω → ℝ} (hind : iIndepFun X μ) {q : ℝ}
    (h : ∀ l, μ.real {ω | X l ω = 0} ≤ 1 - q) :
    μ.real {ω | ∀ l, X l ω = 0} ≤ (1 - q) ^ L := by
  have h1 := hind.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => {(0 : ℝ)})
    fun _ _ => measurableSet_singleton _
  have h2 : {ω | ∀ l, X l ω = 0} = ⋂ l ∈ (Finset.univ : Finset (Fin L)), X l ⁻¹' {(0 : ℝ)} := by
    ext ω
    simp
  rw [h2, measureReal_def, h1, ENNReal.toReal_prod]
  refine (prod_le_pow_of _ _ (fun l => ENNReal.toReal_nonneg) fun l => h l).2.trans
    (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin]

end Outcomes

section Terms
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem expect_half_shift (C : Code ι) (ζ : Word ι → ℂ) (g : Word ι) (N : Op ι) :
    (expect ((1 / 2 : ℂ) • shiftTerm C ζ g) N).re = (expect (shiftTerm C ζ g) N).re / 2 := by
  have h3 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [expect_smul, h3, Complex.re_ofReal_mul]
  ring

theorem expect_parentH (C : Code ι) (ζ : Word ι → ℂ) {m r : ℕ} (P : ParentData C m r)
    (N : Op ι) : (expect (parentH C ζ P) N).re = ∑ j, (expect (checkTerm (P.v j)) N).re +
      ∑ i, (expect (shiftTerm C ζ (P.g i)) N).re := by
  unfold parentH
  rw [expect_add, expect_sum, expect_sum, Complex.add_re, Complex.re_sum, Complex.re_sum]

theorem mean_terms (C : Code ι) (ζ : Word ι → ℂ) {m r : ℕ} (P : ParentData C m r) (N : Op ι) :
    ∑ a, testWeight (Fintype.card ι) m r a * (expect (testEffect C ζ P a) N).re =
      (expect (parentH C ζ P) N).re / ((Fintype.card ι : ℝ) + r) := by
  rw [Fintype.sum_sum_type, expect_parentH, add_div, Finset.sum_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [testWeight, testEffect, Sum.elim_inl]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [testWeight, testEffect, Sum.elim_inr]
    rw [expect_half_shift]
    ring

end Terms

theorem passFail : claimPassFail := by
  intro ι _ _ C hC hR ζ hζ m r P
  have hcard : m + r = Fintype.card ι := by
    rw [P.count.1, P.count.2, finrank_dual]
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exfalso
      apply hC
      have h1 := P.count.2
      rw [h0] at h1
      exact Submodule.finrank_eq_zero.mp h1.symm
    · exact h0
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hn : (Fintype.card ι : ℝ) = m + r := by exact_mod_cast hcard.symm
  have hD : 0 < (Fintype.card ι : ℝ) + r := by positivity
  refine ⟨?_, ?_, ?_, fun N hN => ⟨mean_terms C ζ P N, ?_, ?_⟩⟩
  · rintro (j | i)
    · exact ⟨effect_check _, _, (P.v_low j).2.trans (le_max_left _ _), actsOn_check _⟩
    · refine ⟨effect_shiftFull hζ (P.g_low i).1, _,
        (P.g_low i).2.1.trans (le_max_right _ _), shiftEffect C ζ (P.g i), ?_⟩
      show (1 / 2 : ℂ) • shiftTerm C ζ (P.g i) = _
      rw [shiftTerm_lift, smul_smul]
      norm_num
  · rintro (j | i)
    · show 0 ≤ 1 / ((Fintype.card ι : ℝ) + r)
      positivity
    · show 0 ≤ 2 / ((Fintype.card ι : ℝ) + r)
      positivity
  · rw [Fintype.sum_sum_type]
    simp only [testWeight, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div, mul_div_assoc', ← add_div, div_eq_one_iff_eq hD.ne', hn]
    ring
  · refine div_le_div_of_nonneg_right ?_ hD.le
    rw [expect_parentH]
    exact infidelity_le hζ P hN
  intro Ω _ μ _ L J X hX hJ hind
  have hmean : ∀ l, ∫ ω, X l ω ∂μ =
      (expect (parentH C ζ P) N).re / ((Fintype.card ι : ℝ) + r) := by
    intro l
    rw [mean_of_picks (Integrable.of_mem_Icc 0 1 (hX l).1 (hX l).2) (fun a => (hJ l a).1),
      ← mean_terms C ζ P N]
    exact Finset.sum_congr rfl fun a _ => (hJ l a).2.2
  constructor
  · intro ε δ hε hδ hδ1 hL hF
    have h1 : ∀ l, μ.real {ω | X l ω = 0} ≤ 1 - ε / ((Fintype.card ι : ℝ) + r) := by
      intro l
      refine (prob_zero_le (hX l).1 (hX l).2).trans (sub_le_sub_left ?_ 1)
      rw [hmean l, expect_parentH]
      refine div_le_div_of_nonneg_right ?_ hD.le
      have h2 := infidelity_le hζ P hN
      linarith
    have hLpos : 0 < L := by
      rcases Nat.eq_zero_or_pos L with h0 | h0
      · exfalso
        have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ hδ1)
        have h2 : 0 < ((Fintype.card ι : ℝ) + r) * Real.log (1 / δ) / ε := by positivity
        rw [h0, Nat.cast_zero] at hL
        linarith
      · exact h0
    have h0 : 0 ≤ 1 - ε / ((Fintype.card ι : ℝ) + r) :=
      measureReal_nonneg.trans (h1 ⟨0, hLpos⟩)
    refine (all_zero_le hind h1).trans ?_
    have h3 : 1 - ε / ((Fintype.card ι : ℝ) + r) ≤
        Real.exp (-(ε / ((Fintype.card ι : ℝ) + r))) := by
      have := Real.add_one_le_exp (-(ε / ((Fintype.card ι : ℝ) + r)))
      linarith
    refine (pow_le_pow_left₀ h0 h3 L).trans ?_
    rw [← Real.exp_nat_mul]
    have h4 : Real.log (1 / δ) ≤ L * (ε / ((Fintype.card ι : ℝ) + r)) := by
      rw [div_le_iff₀ hε] at hL
      rw [mul_div_assoc', le_div_iff₀ hD]
      linarith
    rw [one_div, Real.log_inv] at h4
    calc Real.exp (L * -(ε / ((Fintype.card ι : ℝ) + r))) ≤ Real.exp (Real.log δ) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = δ := Real.exp_log hδ
  · intro hψ
    refine ae_all_iff.mpr fun l => ?_
    have h1 : (expect (parentH C ζ P) N).re = 0 := by
      rw [expect_parentH, hψ]
      have h2 : ∀ j, (expect (checkTerm (P.v j)) (phaseMemory C ζ)).re = 0 := fun j => by
        rw [expect_memory]
        exact form_checkTerm_amp ζ (P.v_low j).1
      have h3 : ∀ i, (expect (shiftTerm C ζ (P.g i)) (phaseMemory C ζ)).re = 0 := fun i => by
        rw [expect_memory]
        exact form_shiftTerm_amp hζ (P.g_low i).1 (P.g_low i).2.2
      simp only [h2, h3, Finset.sum_const_zero, add_zero]
    have h4 := hmean l
    rw [h1, zero_div] at h4
    have h5 : 0 ≤ᵐ[μ] X l := by
      filter_upwards [(hX l).2] with ω hω
      exact hω.1
    have h6 := (integral_eq_zero_iff_of_nonneg_ae h5
      (Integrable.of_mem_Icc 0 1 (hX l).1 (hX l).2)).mp h4
    filter_upwards [h6] with ω hω
    exact hω

end Nightfall.GeometryOfStatistics
