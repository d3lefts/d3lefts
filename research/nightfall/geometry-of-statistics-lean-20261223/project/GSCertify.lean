import GSStable

/-! Certifying a phase state from local expectation values (Corollary 12.3). -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight
open MeasureTheory ProbabilityTheory

section Tail
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem nnnorm_two : (‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 = 1 := by
  have h : ‖(1 : ℝ) - (-1)‖₊ = 2 := by
    refine NNReal.eq ?_
    rw [coe_nnnorm, Real.norm_eq_abs]
    norm_num
  rw [h, div_self two_ne_zero, one_pow]

/-- Hoeffding's inequality for `L` independent outcomes in `[-1,1]`. -/
theorem tail_bound {L : ℕ} {X : Fin L → Ω → ℝ} {e : ℝ}
    (hX : ∀ l, AEMeasurable (X l) μ ∧ (∀ᵐ ω ∂μ, X l ω ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∫ ω, X l ω ∂μ = e) (hind : iIndepFun X μ) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | (L : ℝ) * η ≤ ∑ l, (X l ω - e)} ≤ Real.exp (-(L * η ^ 2 / 2)) := by
  have hsub : ∀ l ∈ (Finset.univ : Finset (Fin L)),
      HasSubgaussianMGF (fun ω => X l ω - e) 1 μ := by
    intro l _
    have h := hasSubgaussianMGF_of_mem_Icc (hX l).1 (hX l).2.1
    rw [(hX l).2.2, nnnorm_two] at h
    exact h
  have hi : iIndepFun (fun l ω => X l ω - e) μ :=
    hind.comp (fun _ x => x - e) (fun _ => measurable_id.sub_const _)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi hsub (ε := (L : ℝ) * η)
    (by positivity)
  refine h.trans (le_of_eq ?_)
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    NNReal.coe_natCast]
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · subst h0
    simp
  · have h1 : (L : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp

theorem union_bound {α : Type*} [Fintype α] [Nonempty α] {L : ℕ} {X : α → Fin L → Ω → ℝ}
    {e : α → ℝ} (hX : ∀ a l, AEMeasurable (X a l) μ ∧
      (∀ᵐ ω ∂μ, X a l ω ∈ Set.Icc (-1 : ℝ) 1) ∧ ∫ ω, X a l ω ∂μ = e a)
    (hind : ∀ a, iIndepFun (X a) μ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hL : 2 * Real.log (2 * Fintype.card α / δ) / η ^ 2 ≤ L) :
    1 - δ ≤ μ.real {ω | ∀ a, sampleMean (X a) ω ≤ e a + η} := by
  have hn : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
  have hη2 : 0 < η ^ 2 := by positivity
  have hq : 1 < 2 * (Fintype.card α : ℝ) / δ := by
    rw [lt_div_iff₀ hδ]
    linarith
  have hlog := Real.log_pos hq
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  let bad : α → Set Ω := fun a => {ω | (L : ℝ) * η ≤ ∑ l, (X a l ω - e a)}
  have hbad : ∀ a, μ.real (bad a) ≤ δ / (2 * Fintype.card α) := by
    intro a
    refine (tail_bound (hX a) (hind a) hη).trans ?_
    have h1 : Real.log (2 * Fintype.card α / δ) ≤ L * η ^ 2 / 2 := by
      rw [div_le_iff₀ hη2] at hL
      linarith
    refine (Real.exp_le_exp.mpr (neg_le_neg h1)).trans (le_of_eq ?_)
    rw [Real.exp_neg, Real.exp_log (by linarith), inv_div]
  have hcov : (Set.univ : Set Ω) ⊆
      {ω | ∀ a, sampleMean (X a) ω ≤ e a + η} ∪ ⋃ a, bad a := by
    intro ω _
    by_cases h : ∀ a, sampleMean (X a) ω ≤ e a + η
    · exact Or.inl h
    · right
      push Not at h
      obtain ⟨a, ha⟩ := h
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      unfold sampleMean at ha
      rw [lt_div_iff₀ hL0] at ha
      show (L : ℝ) * η ≤ ∑ l, (X a l ω - e a)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith
  have h1 : μ.real (Set.univ : Set Ω) = 1 := by simp
  have h2 := measureReal_mono (μ := μ) hcov
  have h3 := measureReal_union_le (μ := μ)
    {ω | ∀ a, sampleMean (X a) ω ≤ e a + η} (⋃ a, bad a)
  have h4 := measureReal_iUnion_fintype_le (μ := μ) bad
  have h5 : ∑ a, μ.real (bad a) ≤ δ / 2 := by
    refine (Finset.sum_le_sum fun a _ => hbad a).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h6 : (Fintype.card α : ℝ) ≠ 0 := by linarith
    field_simp
  linarith

/-- An outcome in `[-1,1]` with mean 1 is 1. -/
theorem ae_one {X : Ω → ℝ} (hm : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-1 : ℝ) 1)
    (h : ∫ ω, X ω ∂μ = 1) : ∀ᵐ ω ∂μ, X ω = 1 := by
  have hi : Integrable X μ := Integrable.of_mem_Icc (-1) 1 hm hb
  have h1 : ∫ ω, (1 - X ω) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) hi, h]
    simp
  have h2 : 0 ≤ᵐ[μ] fun ω => 1 - X ω := by
    filter_upwards [hb] with ω hω
    exact sub_nonneg.mpr hω.2
  have h3 := (integral_eq_zero_iff_of_nonneg_ae h2 ((integrable_const _).sub hi)).mp h1
  filter_upwards [h3] with ω hω
  have h4 : 1 - X ω = 0 := hω
  linarith

end Tail

section Observables
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem range_of_effect {O : Op ι} (h : Effect ((1 / 2 : ℂ) • (1 - O))) :
    psd (1 - O) ∧ psd (1 + O) := by
  have h1 := psd_smul h.1 (c := 2) (by norm_num)
  have h2 := psd_smul h.2 (c := 2) (by norm_num)
  have e1 : ((2 : ℝ) : ℂ) • ((1 / 2 : ℂ) • (1 - O)) = 1 - O := by
    rw [smul_smul]
    norm_num
  have e2 : ((2 : ℝ) : ℂ) • (1 - (1 / 2 : ℂ) • (1 - O)) = 1 + O := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast
    ring
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

theorem effect_shiftFull {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1)
    {g : Word ι} (hg : g ∈ C) :
    Effect ((1 / 2 : ℂ) • (1 - rePart (twistedShift C ζ g))) :=
  effect_shift g (shiftPhase_unit hζ hg)

theorem checkOp_acts (v : Word ι) : ActsOn (diffSites v 0) (checkOp v) := by
  refine ⟨1 - (2 : ℂ) • checkTerm (restrictWord (diffSites v 0) v), ?_⟩
  rw [lift_sub, lift_smul, lift_one, ← checkTerm_lift]
  unfold checkTerm
  rw [smul_smul]
  norm_num

theorem shift_acts (C : Code ι) (ζ : Word ι → ℂ) (g : Word ι) :
    ActsOn (diffSites g 0) (rePart (twistedShift C ζ g)) := by
  refine ⟨rePart (phShift (restrictWord (diffSites g 0) g)
    (fun p => shiftPhase C ζ g (extend (diffSites g 0) p))), ?_⟩
  rw [lift_rePart, ← twistedShift_lift]

theorem expect_checkTerm (v : Word ι) {N : Op ι} (hN : density N) :
    (expect (checkTerm v) N).re = (1 - (expect (checkOp v) N).re) / 2 := by
  have h3 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  unfold checkTerm
  rw [expect_smul, expect_sub, expect_one, hN.2, h3, Complex.re_ofReal_mul, Complex.sub_re,
    Complex.one_re]
  ring

theorem expect_shiftTerm (C : Code ι) (ζ : Word ι → ℂ) (g : Word ι) {N : Op ι}
    (hN : density N) : (expect (shiftTerm C ζ g) N).re =
      1 - (expect (rePart (twistedShift C ζ g)) N).re := by
  unfold shiftTerm
  rw [expect_sub, expect_one, hN.2, Complex.sub_re, Complex.one_re]

end Observables

theorem certify : claimCertify := by
  intro ι _ _ C hC hR ζ hζ m r P
  refine ⟨fun j => ?_, fun i => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := range_of_effect (O := checkOp (P.v j)) (effect_check (P.v j))
    exact ⟨h1, h2, _, (P.v_low j).2.trans (le_max_left _ _), checkOp_acts _⟩
  · obtain ⟨h1, h2⟩ := range_of_effect (effect_shiftFull hζ (P.g_low i).1)
    exact ⟨h1, h2, _, (P.g_low i).2.1.trans (le_max_right _ _), shift_acts C ζ _⟩
  intro N hN Ω _ μ _ L Z U hZ hU iZ iU
  have hcard : m + r = Fintype.card ι := by
    rw [P.count.1, P.count.2, finrank_dual]
  constructor
  · intro η δ hη hδ hδ1 hL
    have hrpos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · exfalso
        apply hC
        have h1 := P.count.2
        rw [h0] at h1
        exact Submodule.finrank_eq_zero.mp h1.symm
      · exact h0
    haveI : Nonempty (Fin m ⊕ Fin r) := ⟨Sum.inr ⟨0, hrpos⟩⟩
    have hc : Fintype.card (Fin m ⊕ Fin r) = Fintype.card ι := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcard]
    let X : Fin m ⊕ Fin r → Fin L → Ω → ℝ := Sum.elim Z U
    let e : Fin m ⊕ Fin r → ℝ := Sum.elim (fun j => (expect (checkOp (P.v j)) N).re)
      (fun i => (expect (rePart (twistedShift C ζ (P.g i))) N).re)
    have hb := union_bound (μ := μ) (X := X) (e := e)
      (by rintro (j | i) l; exacts [hZ j l, hU i l])
      (by rintro (j | i); exacts [iZ j, iU i]) hη hδ hδ1 (by rw [hc]; exact hL)
    refine hb.trans (measureReal_mono fun ω hω => ?_)
    have h1 : ∀ j, sampleMean (Z j) ω ≤ (expect (checkOp (P.v j)) N).re + η :=
      fun j => hω (Sum.inl j)
    have h2 : ∀ i, sampleMean (U i) ω ≤ (expect (rePart (twistedShift C ζ (P.g i))) N).re + η :=
      fun i => hω (Sum.inr i)
    have h3 := infidelity_le hζ P hN
    simp only [expect_checkTerm _ hN, expect_shiftTerm C ζ _ hN] at h3
    have h4 : ∑ j, (1 - (expect (checkOp (P.v j)) N).re) / 2 ≤
        ∑ j, ((1 - sampleMean (Z j) ω) / 2 + η / 2) :=
      Finset.sum_le_sum fun j _ => by linarith [h1 j]
    have h5 : ∑ i, (1 - (expect (rePart (twistedShift C ζ (P.g i))) N).re) ≤
        ∑ i, ((1 - sampleMean (U i) ω) + η) :=
      Finset.sum_le_sum fun i _ => by linarith [h2 i]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h4 h5
    have h6 : (Fintype.card ι : ℝ) = m + r := by exact_mod_cast hcard.symm
    show 1 - energyEstimate Z U ω - ((Fintype.card ι : ℝ) + r) / 2 * η ≤ fidelity C ζ N
    unfold energyEstimate
    rw [h6]
    linarith
  · intro hψ hL
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have h1 : ∀ j, (expect (checkOp (P.v j)) N).re = 1 := by
      intro j
      have h := expect_checkTerm (P.v j) hN
      rw [hψ, expect_memory, form_checkTerm_amp ζ (P.v_low j).1] at h
      rw [hψ]
      linarith
    have h2 : ∀ i, (expect (rePart (twistedShift C ζ (P.g i))) N).re = 1 := by
      intro i
      have h := expect_shiftTerm C ζ (P.g i) hN
      rw [hψ, expect_memory, form_shiftTerm_amp hζ (P.g_low i).1 (P.g_low i).2.2] at h
      rw [hψ]
      linarith
    have h3 : ∀ᵐ ω ∂μ, ∀ j l, Z j l ω = 1 := by
      refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun l => ?_
      exact ae_one (hZ j l).1 (hZ j l).2.1 ((hZ j l).2.2.trans (h1 j))
    have h4 : ∀ᵐ ω ∂μ, ∀ i l, U i l ω = 1 := by
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun l => ?_
      exact ae_one (hU i l).1 (hU i l).2.1 ((hU i l).2.2.trans (h2 i))
    filter_upwards [h3, h4] with ω hz hu
    unfold energyEstimate sampleMean
    simp only [hz, hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, div_self hL', sub_self, zero_div, mul_zero, add_zero]

end Nightfall.GeometryOfStatistics
