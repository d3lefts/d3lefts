import DRProc

/-! # Coherent evolution: Lemma 5.1 and Theorem 5.4 -/

open MeasureTheory Set Filter Topology

namespace Nightfall.Realization

section Coherent
variable {𝒞 H : Type} [Fintype 𝒞] [DecidableEq 𝒞] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ħ T : ℝ} {R : Resolution 𝒞 H} {Ham : ℝ → H →L[ℂ] H} {ψ : ℝ → H}

theorem quad_ac (hac : AbsolutelyContinuousOnInterval ψ 0 T) (L : H →L[ℂ] H) :
    AbsolutelyContinuousOnInterval (fun t => (inner ℂ (ψ t) (L (ψ t))).re) 0 T := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hac.continuousOn
  refine ac_of_dist_le (K := 2 * M * ‖L‖) hac fun x hx y hy => ?_
  have h1 := hM x hx
  have h2 := hM y hy
  rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have e : inner ℂ (ψ x) (L (ψ x)) - inner ℂ (ψ y) (L (ψ y)) =
      inner ℂ (ψ x - ψ y) (L (ψ x)) + inner ℂ (ψ y) (L (ψ x - ψ y)) := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have a1 : ‖inner ℂ (ψ x - ψ y) (L (ψ x))‖ ≤ ‖ψ x - ψ y‖ * (‖L‖ * M) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) (norm_nonneg _))
  have a2 : ‖inner ℂ (ψ y) (L (ψ x - ψ y))‖ ≤ M * (‖L‖ * ‖ψ x - ψ y‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul h2 (L.le_opNorm _) (norm_nonneg _)
      ((norm_nonneg _).trans h2))
  linarith

theorem quad_deriv {A L : H →L[ℂ] H} (hA : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y))
    (hL : ∀ x y, inner ℂ (L x) y = inner ℂ x (L y)) {t : ℝ}
    (h : HasDerivAt ψ (-(Complex.I / ħ) • A (ψ t)) t) :
    HasDerivAt (fun s => (inner ℂ (ψ s) (L (ψ s))).re) (2 / ħ * (inner ℂ (ψ t) (L (A (ψ t)))).im)
      t := by
  have h1 : HasDerivAt (fun s => L (ψ s)) (L (-(Complex.I / ħ) • A (ψ t))) t :=
    (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.inner ℂ h1)
  refine h2.congr_deriv ?_
  have e : inner ℂ (A (ψ t)) (L (ψ t)) = (starRingEnd ℂ) (inner ℂ (ψ t) (L (A (ψ t)))) := by
    rw [inner_conj_symm, hL]
  show (inner ℂ (ψ t) (L (-(Complex.I / ħ) • A (ψ t))) +
    inner ℂ (-(Complex.I / ħ) • A (ψ t)) (L (ψ t))).re = _
  rw [map_smul, inner_smul_right, inner_smul_left, e]
  generalize inner ℂ (ψ t) (L (A (ψ t))) = z
  have hc : -(Complex.I / (ħ : ℂ)) = ((ħ⁻¹ : ℝ) : ℂ) * (-Complex.I) := by
    push_cast; rw [div_eq_mul_inv]; ring
  rw [hc]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, neg_neg]
  ring

theorem self_im {A : H →L[ℂ] H} (hA : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y)) (x : H) :
    (inner ℂ x (A x)).im = 0 := by
  have h : (starRingEnd ℂ) (inner ℂ x (A x)) = inner ℂ x (A x) := by
    rw [inner_conj_symm, hA]
  exact Complex.conj_eq_iff_im.1 h

theorem bornW_eq (R : Resolution 𝒞 H) (x : H) (c : 𝒞) : bornW R x c = ‖R.P c x‖ ^ 2 := by
  unfold bornW
  rw [← R.idem c x, ← R.selfAdj, inner_self_eq_norm_sq_to_K, R.idem]
  norm_cast

theorem bornW_nonneg (R : Resolution 𝒞 H) (x : H) (c : 𝒞) : 0 ≤ bornW R x c := by
  rw [bornW_eq]; positivity

theorem bornW_sum (R : Resolution 𝒞 H) (x : H) : ∑ c, bornW R x c = ‖x‖ ^ 2 := by
  unfold bornW
  rw [← Complex.re_sum, ← inner_sum, R.complete, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem curr_anti {A : H →L[ℂ] H} (hA : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y)) (x : H)
    (c d : 𝒞) : curr ħ R A x c d = -curr ħ R A x d c := by
  have e : inner ℂ x (R.P d (A (R.P c x))) =
      (starRingEnd ℂ) (inner ℂ x (R.P c (A (R.P d x)))) := by
    rw [inner_conj_symm, R.selfAdj, hA, ← R.selfAdj]
  unfold curr
  rw [e, Complex.conj_im]; ring

theorem curr_self {A : H →L[ℂ] H} (hA : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y)) (x : H)
    (c : 𝒞) : curr ħ R A x c c = 0 := by
  have := curr_anti (ħ := ħ) (R := R) hA x c c
  linarith

theorem curr_sum {A : H →L[ℂ] H} (hA : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y)) (x : H)
    (c : 𝒞) : ∑ d ∈ Finset.univ.erase c, curr ħ R A x c d =
      2 / ħ * (inner ℂ x (R.P c (A x))).im := by
  rw [Finset.sum_erase _ (curr_self hA x c)]
  unfold curr
  rw [← Finset.mul_sum, ← Complex.im_sum, ← inner_sum, ← map_sum, ← map_sum, R.complete]

theorem curr_zero {A : H →L[ℂ] H} (x : H) (c d : 𝒞) (h : bornW R x d = 0) :
    curr ħ R A x c d = 0 := by
  rw [bornW_eq] at h
  have h1 : R.P d x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  unfold curr
  rw [h1]; simp

/-- Elementary non-counterflow is one of the representatives. -/
theorem noncounter_rep {A : H →L[ℂ] H} (hA : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y)) {x : H}
    {F : 𝒞 → 𝒞 → ℝ} (h : NonCounterflow (curr ħ R A x) F) :
    Represents (curr ħ R A x) F (bornW R x) := by
  refine ⟨h.1, h.2.1, fun c d hcd => (h.2.2 c d hcd).1, fun c d h0 => ?_⟩
  by_cases hcd : c = d
  · rw [hcd]; exact h.2.1 d
  obtain ⟨h1, h2⟩ := h.2.2 c d hcd
  have hJ : curr ħ R A x c d = 0 := by
    rcases h0 with h0 | h0
    · rw [curr_anti hA, curr_zero _ _ _ h0, neg_zero]
    · exact curr_zero _ _ _ h0
  rw [hJ] at h1
  have h3 : F d c = F c d := by linarith
  rw [h3] at h2
  simpa using h2

theorem IsCoherent.born_deriv (h : IsCoherent ħ T Ham ψ) (c : 𝒞) :
    ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt (fun s => bornW R (ψ s) c)
      (∑ d ∈ Finset.univ.erase c, curr ħ R (Ham t) (ψ t) c d) t := by
  filter_upwards [h.eq] with t ht hts
  rw [curr_sum (h.herm t)]
  exact quad_deriv (h.herm t) (R.selfAdj c) (ht hts)

theorem IsCoherent.norm_one (h : IsCoherent ħ T Ham ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖ψ t‖ = 1 := by
  have hid : ∀ x y : H, inner ℂ (ContinuousLinearMap.id ℂ H x) y =
      inner ℂ x (ContinuousLinearMap.id ℂ H y) := fun _ _ => rfl
  have h1 := (ac_integral h.time.le (quad_ac h.ac (ContinuousLinearMap.id ℂ H)) (g' := fun _ => 0)
    (by
      filter_upwards [h.eq] with t ht hts
      have := quad_deriv (h.herm t) hid (ht hts)
      refine this.congr_deriv ?_
      show 2 / ħ * (inner ℂ (ψ t) (Ham t (ψ t))).im = 0
      rw [self_im (h.herm t), mul_zero])).2 0 t le_rfl ht.1 ht.2
  rw [intervalIntegral.integral_zero] at h1
  have e : ∀ s, (inner ℂ (ψ s) (ContinuousLinearMap.id ℂ H (ψ s))).re = ‖ψ s‖ ^ 2 := by
    intro s
    show (inner ℂ (ψ s) (ψ s)).re = _
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  simp only [e, h.unit] at h1
  have h2 : ‖ψ t‖ ^ 2 = 1 := by linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

end Coherent

theorem proof_5_1 : claim_5_1 := by
  intro 𝒞 H _ _ _ _ _ ħ T R Ham ψ h
  refine ⟨fun t ht => ⟨fun c => bornW_nonneg R _ c, ?_, fun c d => curr_anti (h.herm t) _ c d,
    fun c => curr_self (h.herm t) _ c⟩, ?_, ?_⟩
  · rw [bornW_sum, h.norm_one ht]; norm_num
  · have := ae_all_iff.2 fun c => h.born_deriv (R := R) c
    filter_upwards [this] with t ht hts c
    exact ht c hts
  · intro hc t ht c
    have hψ : ContinuousOn ψ (Icc 0 T) := by
      have := h.ac.continuousOn
      rwa [uIcc_of_le h.time.le] at this
    refine hasDerivWithin_of_integral (a := 0) h.time.le
      (g' := fun t => ∑ d ∈ Finset.univ.erase c, curr ħ R (Ham t) (ψ t) c d) ?_ ?_ ht
    · refine contOn_fsum _ fun d _ => ?_
      unfold curr
      refine continuousOn_const.mul (Complex.continuous_im.comp_continuousOn ?_)
      refine ContinuousOn.inner hψ ((R.P c).continuous.comp_continuousOn (hc.clm_apply
        ((R.P d).continuous.comp_continuousOn hψ)))
    · intro s hs
      rw [(ac_integral h.time.le (quad_ac h.ac (R.P c)) (h.born_deriv (R := R) c)).2 0 s le_rfl
        hs.1 hs.2]
      unfold bornW; ring

section Model
variable {𝒞 H Ω : Type} [Fintype 𝒞] [DecidableEq 𝒞] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [MeasurableSpace Ω] (M : Model 𝒞 H Ω)

/-- The Born weights along the coherent state. -/
noncomputable def Model.p (c : 𝒞) (t : ℝ) : ℝ := bornW M.R (M.ψ t) c

/-- The minimal-current rates. -/
noncomputable def Model.q : 𝒞 → 𝒞 → ℝ → ℝ := rateOf M.F M.p

/-- `q p = F`, also at zero weight. -/
theorem Model.rate_mul {t : ℝ} (ht : t ∈ Icc 0 M.T) {c d : 𝒞} (hcd : c ≠ d) :
    M.q c d t * M.p d t = M.F c d t := by
  unfold Model.q rateOf
  split_ifs with h
  · exact div_mul_cancel₀ _ h.ne'
  · have h0 : bornW M.R (M.ψ t) d = 0 := le_antisymm (not_lt.1 h) (bornW_nonneg _ _ _)
    have h4 : M.F c d t = 0 := (M.traffic t ht).2.2.2 c d (Or.inr h0)
    rw [h4, zero_mul]

theorem Model.born_forward : IsForward M.T M.q M.p := by
  intro c
  refine ⟨quad_ac M.coh.ac (M.R.P c), ?_⟩
  filter_upwards [M.coh.born_deriv (R := M.R) c] with t ht hts
  refine (ht hts).congr_deriv ?_
  unfold inflow
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d ≠ c := Finset.ne_of_mem_erase hd
  have ht' : t ∈ Icc 0 M.T := ⟨hts.1.le, hts.2.le⟩
  rw [M.rate_mul ht' hd'.symm, M.rate_mul ht' hd']
  exact ((M.traffic t ht').2.2.1 c d hd'.symm).symm

theorem Model.born [FiniteDimensional ℂ H] {t : ℝ} (ht : t ∈ Icc 0 M.T) (c : 𝒞) :
    M.μ.real {ω | M.X t ω = c} = M.p c t := by
  haveI := M.prob
  have h := M.regular _ _ (M.jump.forward M.coh.time.le) M.born_forward
    (fun c => by rw [pm_univ, M.init]) (fun _ => rfl) t ht c
  rw [pm_univ] at h
  exact h

theorem Model.regular' : ForwardUnique M.T M.q fun c => M.μ.real {ω | M.X 0 ω = c} := by
  have : (fun c => M.μ.real {ω | M.X 0 ω = c}) = bornW M.R (M.ψ 0) := funext M.init
  rw [this]; exact M.regular

end Model

theorem proof_5_4 : claim_5_4 := by
  intro 𝒞 H Ω _ _ _ _ _ _ M t ht c
  exact M.born ht c

end Nightfall.Realization
