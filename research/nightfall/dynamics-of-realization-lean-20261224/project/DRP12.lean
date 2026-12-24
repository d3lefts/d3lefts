import DRS12
import DRP6
import DRP8

/-! # Additions of version 1.3: proofs of Theorems 5.6, 6.4, 6.5 and 8.8 -/

open MeasureTheory Set Filter Topology

namespace Nightfall.Realization

/-! ### Theorem 5.6 -/

theorem admissible_ge {C : Type} {J G : C → C → ℝ} (hJ : ∀ c d, J c d = -J d c)
    (h : Admissible J G) (c d : C) : posPart' J c d ≤ G c d := by
  have hd : ∀ c, J c c = 0 := fun c => by have := hJ c c; linarith
  by_cases hcd : c = d
  · subst hcd; simp [posPart', hd, h.2.1]
  · refine max_le ?_ (h.1 c d)
    have := h.2.2 c d hcd
    have := h.1 d c
    linarith

theorem pos_admissible {C : Type} {J : C → C → ℝ} (hJ : ∀ c d, J c d = -J d c) :
    Admissible J (posPart' J) := by
  have hd : ∀ c, J c c = 0 := fun c => by have := hJ c c; linarith
  refine ⟨fun c d => le_max_right _ _, fun c => by simp [posPart', hd], fun c d _ => ?_⟩
  simp only [posPart']
  rw [hJ d c]
  rcases le_total (J c d) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -J c d)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith : -J c d ≤ 0)]; ring

theorem noncounter_pos {C : Type} [Fintype C] [DecidableEq C] {J F : C → C → ℝ}
    (hJ : ∀ c d, J c d = -J d c) (h : NonCounterflow J F) : F = posPart' J := by
  have hd : ∀ c, J c c = 0 := fun c => by have := hJ c c; linarith
  funext c d
  by_cases hcd : c = d
  · subst hcd; simp [posPart', hd, h.2.1]
  · obtain ⟨h1, h2⟩ := h.2.2 c d hcd
    have a := h.1 c d
    have b := h.1 d c
    simp only [posPart']
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [max_eq_right (by linarith), h3]
    · rw [max_eq_left (by linarith)]; linarith

theorem proof_5_6 : claim_5_6 := by
  intro C _ _ J hJ F
  have hp := pos_admissible hJ
  refine ⟨⟨noncounter_pos hJ, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro rfl
    refine ⟨hp.1, hp.2.1, fun c d hcd => ⟨hp.2.2 c d hcd, ?_⟩⟩
    simp only [posPart']
    rw [hJ d c]
    rcases le_total (J c d) 0 with h | h
    · rw [max_eq_right h, zero_mul]
    · rw [max_eq_right (by linarith : -J c d ≤ 0), mul_zero]
  · rintro ⟨hF, hmin⟩
    have h1 := hmin _ hp
    have h2 : ∑ c, ∑ d, (F c d - posPart' J c d) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ =>
        sub_nonneg.2 (admissible_ge hJ hF c d))
      simp only [Finset.sum_sub_distrib]
      linarith
    funext c d
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => Finset.sum_nonneg fun d _ =>
      sub_nonneg.2 (admissible_ge hJ hF c d)).1 h2 c (Finset.mem_univ c)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun d _ =>
      sub_nonneg.2 (admissible_ge hJ hF c d)).1 h3 d (Finset.mem_univ d)
    linarith
  · rintro rfl
    exact ⟨hp, fun G hG => Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ =>
      admissible_ge hJ hG c d⟩
  · have h0 : ∑ c, ∑ d, J c d = 0 := by
      have h1 : ∑ c, ∑ d, J c d = -∑ c, ∑ d, J c d := by
        conv_lhs => rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => hJ d c
      linarith
    have h1 : ∀ c d, posPart' J c d = 1 / 2 * |J c d| + 1 / 2 * J c d := by
      intro c d
      simp only [posPart']
      rcases le_total (J c d) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h0]; ring

/-! ### Theorem 6.4 -/

section Blocks
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem block_of_im {P Q Ham : H →L[ℂ] H} (hP : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (hPi : ∀ x, P (P x) = P x) (hPQ : ∀ x, P (Q x) = 0)
    (h : ∀ ψ, (inner ℂ ψ (Q (Ham (P ψ)))).im = 0) (x : H) : Q (Ham (P x)) = 0 := by
  set w := Q (Ham (P x)) with hw
  have hPw : P w = 0 := hPQ _
  have h1 : P (P x + Complex.I • w) = P x := by
    rw [map_add, map_smul, hPw, smul_zero, add_zero, hPi]
  have h2 := h (P x + Complex.I • w)
  rw [h1, ← hw, inner_add_left, inner_smul_left, hP, hPw, inner_zero_right, zero_add,
    inner_self_eq_norm_sq_to_K, Complex.conj_I] at h2
  have h3 : ((-Complex.I) * ((‖w‖ : ℂ)) ^ 2).im = -‖w‖ ^ 2 := by
    rw [← Complex.ofReal_pow, neg_mul, Complex.neg_im, Complex.im_mul_ofReal, Complex.I_im,
      one_mul]
  have h4 : -‖w‖ ^ 2 = 0 := h3.symm.trans h2
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (neg_eq_zero.1 h4))

end Blocks

theorem proof_6_4 : claim_6_4 := by
  constructor
  · intro H _ _ P Q Ham hP hQ hPi hQi hPQ hH
    refine ⟨⟨fun h ψ => by rw [h, inner_zero_right]; rfl, block_of_im hP hPi hPQ⟩,
      ⟨fun h u v hu hv => ?_, fun h x => ?_⟩⟩
    · rw [← hu, hQ, ← hv, h, inner_zero_right]
    · have h1 := h (Q (Ham (P x))) (P x) (hQi _) (hPi _)
      exact inner_self_eq_zero.1 (by rw [← hQ, hQi]; exact h1)
  · intro 𝒞 H _ _ _ _ ħ R Ham q hħ hH
    have e1 : ∀ d y, ∑ e, (q e : ℂ) • R.P e (R.P d y) = (q d : ℂ) • R.P d y := by
      intro d y
      rw [Finset.sum_eq_single d]
      · rw [R.idem]
      · intro e _ he; rw [R.orth e d he, smul_zero]
      · simp
    have e2 : ∀ c z, R.P c (∑ e, (q e : ℂ) • R.P e z) = (q c : ℂ) • R.P c z := by
      intro c z
      rw [map_sum, Finset.sum_eq_single c]
      · rw [map_smul, R.idem]
      · intro e _ he; rw [map_smul, R.orth c e he.symm, smul_zero]
      · simp
    constructor
    · intro h c d hcd ψ
      have h1 := congrArg (R.P c) (h (R.P d ψ))
      rw [e1, e2, map_smul, map_smul] at h1
      have h2 : ((q d : ℂ) - q c) • R.P c (Ham (R.P d ψ)) = 0 := by
        rw [sub_smul, h1, sub_self]
      have h3 : R.P c (Ham (R.P d ψ)) = 0 := by
        rcases smul_eq_zero.1 h2 with h3 | h3
        · exact absurd (Complex.ofReal_injective (sub_eq_zero.1 h3)).symm hcd
        · exact h3
      unfold curr
      rw [h3, inner_zero_right]; simp
    · intro h x
      have hb : ∀ c d, q c ≠ q d → ∀ x, R.P c (Ham (R.P d x)) = 0 := by
        intro c d hcd
        have hne : c ≠ d := fun e => hcd (by rw [e])
        refine block_of_im (R.selfAdj d) (R.idem d) (R.orth d c hne.symm) fun ψ => ?_
        have h1 := h c d hcd ψ
        unfold curr at h1
        exact (mul_eq_zero.1 h1).resolve_left (div_pos two_pos hħ).ne'
      have hL : Ham (∑ d, (q d : ℂ) • R.P d x) =
          ∑ d, ∑ c, (q d : ℂ) • R.P c (Ham (R.P d x)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [map_smul, ← Finset.smul_sum, R.complete]
      have hR : ∑ c, (q c : ℂ) • R.P c (Ham x) =
          ∑ c, ∑ d, (q c : ℂ) • R.P c (Ham (R.P d x)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.smul_sum, ← map_sum, ← map_sum, R.complete]
      rw [hL, hR, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      by_cases hcd : q c = q d
      · rw [hcd]
      · rw [hb c d hcd, smul_zero, smul_zero]

/-! ### Theorem 6.5, the limit -/

section Limit
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ħ T : ℝ}
  {Ham : ℝ → H →L[ℂ] H} {ψ : ℝ → H}

theorem coh_re (h : IsCoherent ħ T Ham ψ) (hc : ContinuousOn Ham (Icc 0 T)) (x : H) {t : ℝ}
    (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun s => (inner ℂ x (ψ s)).re)
      (inner ℂ x (-(Complex.I / ħ) • Ham t (ψ t))).re (Icc 0 T) t := by
  have hψ : ContinuousOn ψ (Icc 0 T) := by
    have := h.ac.continuousOn
    rwa [uIcc_of_le h.time.le] at this
  have hac : AbsolutelyContinuousOnInterval (fun s => (inner ℂ x (ψ s)).re) 0 T := by
    refine ac_of_dist_le (K := ‖x‖) h.ac fun a _ b _ => ?_
    rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_re, ← inner_sub_right]
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have hd : ∀ᵐ s, s ∈ Ioo 0 T → HasDerivAt (fun s => (inner ℂ x (ψ s)).re)
      (inner ℂ x (-(Complex.I / ħ) • Ham s (ψ s))).re s := by
    filter_upwards [h.eq] with s hs hsI
    have h1 := ((innerSL ℂ x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hs hsI)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1
  refine hasDerivWithin_of_integral (a := 0) h.time.le
    (g' := fun s => (inner ℂ x (-(Complex.I / ħ) • Ham s (ψ s))).re) ?_ (fun s hs => ?_) ht
  · refine Complex.continuous_re.comp_continuousOn ?_
    exact ContinuousOn.inner continuousOn_const ((hc.clm_apply hψ).const_smul _)
  · rw [(ac_integral h.time.le hac hd).2 0 s le_rfl hs.1 hs.2]; ring

theorem coh_deriv [FiniteDimensional ℂ H] (h : IsCoherent ħ T Ham ψ)
    (hc : ContinuousOn Ham (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt ψ (-(Complex.I / ħ) • Ham t (ψ t)) (Icc 0 T) t := by
  let b := stdOrthonormalBasis ℂ H
  have him : ∀ x y : H, (inner ℂ x y).im = (inner ℂ (Complex.I • x) y).re := by
    intro x y
    rw [inner_smul_left, Complex.conj_I]
    simp
  have hx : ∀ x, HasDerivWithinAt (fun s => inner ℂ x (ψ s))
      (inner ℂ x (-(Complex.I / ħ) • Ham t (ψ t))) (Icc 0 T) t := by
    intro x
    have h1 := (coh_re h hc x ht).ofReal_comp
    have h2 := ((coh_re h hc (Complex.I • x) ht).ofReal_comp).mul_const Complex.I
    have h3 := h1.add h2
    simp only [← him] at h3
    refine (h3.congr_deriv (Complex.re_add_im _)).congr (fun s _ => ?_) ?_
    · exact (Complex.re_add_im _).symm
    · exact (Complex.re_add_im _).symm
  have h1 : HasDerivWithinAt (fun s => ∑ i, inner ℂ (b i) (ψ s) • b i)
      (∑ i, inner ℂ (b i) (-(Complex.I / ħ) • Ham t (ψ t)) • b i) (Icc 0 T) t :=
    HasDerivWithinAt.fun_sum fun i _ => (hx (b i)).smul_const (b i)
  simp only [b.sum_repr'] at h1
  exact h1

/-- `‖QHP + PHQ‖ = ‖[H,P]‖`. -/
theorem norm_offdiag {P A : H →L[ℂ] H} (hP : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (hPi : ∀ x, P (P x) = P x) :
    ‖(ContinuousLinearMap.id ℂ H - P).comp (A.comp P) +
      P.comp (A.comp (ContinuousLinearMap.id ℂ H - P))‖ = ‖A.comp P - P.comp A‖ := by
  set V := (ContinuousLinearMap.id ℂ H - P).comp (A.comp P) +
      P.comp (A.comp (ContinuousLinearMap.id ℂ H - P)) with hV
  set C := A.comp P - P.comp A with hC
  let W : H →L[ℂ] H := P - (ContinuousLinearMap.id ℂ H - P)
  have hWx : ∀ x, W x = P x - (x - P x) := fun x => rfl
  have hWW : ∀ x, W (W x) = x := by
    intro x; simp only [hWx, map_sub, hPi]; abel
  have hWs : ∀ x y, inner ℂ (W x) y = inner ℂ x (W y) := by
    intro x y
    simp only [hWx, inner_sub_left, inner_sub_right, hP]
  have hWn : ∀ x, ‖W x‖ = ‖x‖ := by
    intro x
    have h1 : inner ℂ (W x) (W x) = inner ℂ x x := by rw [hWs, hWW]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖W x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  have hCx : ∀ x, C x = A (P x) - P (A x) := fun x => rfl
  have hVx : ∀ x, V x = (A (P x) - P (A (P x))) + P (A (x - P x)) := fun x => rfl
  have e1 : ∀ x, V x = C (W x) := by
    intro x
    rw [hVx, hCx, hWx]
    simp only [map_sub, hPi]; abel
  have e2 : ∀ x, C x = V (W x) := by
    intro x; rw [e1, hWW]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    rw [e1, ← hWn x]; exact C.le_opNorm _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    rw [e2, ← hWn x]; exact V.le_opNorm _

theorem slope_lim {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {f' : E}
    (hT : 0 < T) (h : HasDerivWithinAt f f' (Icc 0 T) 0) (h0 : f 0 = 0) :
    Tendsto (fun t => t⁻¹ • f t) (𝓝[>] 0) (𝓝 f') := by
  have h1 := hasDerivWithinAt_iff_tendsto_slope.1 (h.mono Ioc_subset_Icc_self)
  have e : Ioc 0 T \ {0} = Ioc 0 T := by
    ext x; simp only [mem_diff, mem_singleton_iff, mem_Ioc]
    exact ⟨fun h => h.1, fun h => ⟨h, h.1.ne'⟩⟩
  rw [e, nhdsWithin_Ioc_eq_nhdsGT hT] at h1
  refine h1.congr fun t => ?_
  rw [slope_def_module, h0, sub_zero, sub_zero]

theorem comm_cont {P : H →L[ℂ] H} (hc : ContinuousOn Ham (Icc 0 T)) :
    ContinuousOn (fun s => ‖(Ham s).comp P - P.comp (Ham s)‖) (Icc 0 T) :=
  ((hc.clm_comp continuousOn_const).sub (continuousOn_const.clm_comp hc)).norm

theorem leak_limit [FiniteDimensional ℂ H] (h : IsCoherent ħ T Ham ψ)
    (hc : ContinuousOn Ham (Icc 0 T)) {P : H →L[ℂ] H}
    (hP : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y)) (hPi : ∀ x, P (P x) = P x)
    (h0 : P (ψ 0) = ψ 0) :
    let Q : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - P
    let V : H →L[ℂ] H := Q.comp ((Ham 0).comp P) + P.comp ((Ham 0).comp Q)
    V ≠ 0 →
    Tendsto (fun t => ‖Q (ψ t)‖ ^ 2 / commInt ħ Ham P t ^ 2) (𝓝[>] 0)
      (𝓝 (‖V (ψ 0)‖ ^ 2 / ‖V‖ ^ 2)) ∧ ‖V (ψ 0)‖ ^ 2 / ‖V‖ ^ 2 ≤ 1 := by
  intro Q V hV
  have hT := h.time
  have h0T : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hQ0 : Q (ψ 0) = 0 := by
    show ψ 0 - P (ψ 0) = 0
    rw [h0, sub_self]
  have hVψ : V (ψ 0) = Q (Ham 0 (ψ 0)) := by
    show Q (Ham 0 (P (ψ 0))) + P (Ham 0 (Q (ψ 0))) = _
    rw [hQ0, h0, map_zero, map_zero, add_zero]
  have hVn : ‖V‖ = ‖(Ham 0).comp P - P.comp (Ham 0)‖ := norm_offdiag hP hPi
  have hVpos : 0 < ‖V‖ := norm_pos_iff.2 hV
  constructor
  · have d1 : HasDerivWithinAt (fun t => Q (ψ t)) (Q (-(Complex.I / ħ) • Ham 0 (ψ 0))) (Icc 0 T) 0 :=
      (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 (coh_deriv h hc h0T)
    have l1 := (slope_lim hT d1 hQ0).norm
    have d2 : HasDerivWithinAt (fun t => ∫ s in (0:ℝ)..t, ‖(Ham s).comp P - P.comp (Ham s)‖)
        ‖(Ham 0).comp P - P.comp (Ham 0)‖ (Icc 0 T) 0 :=
      hasDerivWithin_of_integral (a := 0) hT.le (g' := fun s => ‖(Ham s).comp P - P.comp (Ham s)‖)
        (comm_cont hc) (fun t _ => by simp) h0T
    have d3 : HasDerivWithinAt (commInt ħ Ham P) (1 / ħ * ‖V‖) (Icc 0 T) 0 := by
      rw [hVn]; exact d2.const_mul (1 / ħ)
    have l2 := slope_lim hT d3 (by simp [commInt])
    have hne : 1 / ħ * ‖V‖ ≠ 0 := (mul_pos (one_div_pos.2 h.hbar) hVpos).ne'
    have l3 := (l1.pow 2).div (l2.pow 2) (pow_ne_zero 2 hne)
    have e : ‖Q (-(Complex.I / ħ) • Ham 0 (ψ 0))‖ ^ 2 / (1 / ħ * ‖V‖) ^ 2 =
        ‖V (ψ 0)‖ ^ 2 / ‖V‖ ^ 2 := by
      rw [map_smul, norm_smul, ← hVψ, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg h.hbar.le, mul_pow, mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero 2 (one_div_pos.2 h.hbar).ne')
    rw [e] at l3
    refine l3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (t⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (ne_of_gt ht))
    show ‖t⁻¹ • Q (ψ t)‖ ^ 2 / (t⁻¹ • commInt ħ Ham P t) ^ 2 = _
    rw [norm_smul, smul_eq_mul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_div_mul_left _ _ ht0
  · rw [div_le_one (by positivity)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have := V.le_opNorm (ψ 0)
    rwa [h.unit, mul_one] at this

end Limit

/-! ### Theorem 6.5, the clock -/

section Rabi

theorem rabi_apply (ħ ω : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    rabiH ħ ω v 0 = ((ħ * ω / 2 : ℝ) : ℂ) * v 1 ∧ rabiH ħ ω v 1 = ((ħ * ω / 2 : ℝ) : ℂ) * v 0 :=
  ⟨rfl, rfl⟩

theorem cellP_apply (c i : Fin 2) (v : EuclideanSpace ℂ (Fin 2)) :
    cellP c v i = if i = c then v i else 0 := rfl

theorem norm2 (v : EuclideanSpace ℂ (Fin 2)) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem rabi_comm {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω) :
    ‖(rabiH ħ ω).comp (cellP 0) - (cellP 0).comp (rabiH ħ ω)‖ = ħ * ω / 2 := by
  have ha : 0 < ħ * ω / 2 := by positivity
  set C := (rabiH ħ ω).comp (cellP 0) - (cellP 0).comp (rabiH ħ ω) with hC
  have c0 : ∀ v, C v 0 = -(((ħ * ω / 2 : ℝ) : ℂ) * v 1) := by
    intro v
    show rabiH ħ ω (cellP 0 v) 0 - cellP 0 (rabiH ħ ω v) 0 = _
    rw [(rabi_apply ħ ω _).1, cellP_apply, cellP_apply, if_neg (by decide), if_pos rfl,
      (rabi_apply ħ ω _).1]
    ring
  have c1 : ∀ v, C v 1 = ((ħ * ω / 2 : ℝ) : ℂ) * v 0 := by
    intro v
    show rabiH ħ ω (cellP 0 v) 1 - cellP 0 (rabiH ħ ω v) 1 = _
    rw [(rabi_apply ħ ω _).2, cellP_apply, cellP_apply, if_pos rfl, if_neg (by decide)]
    ring
  have hn : ∀ v, ‖C v‖ = ħ * ω / 2 * ‖v‖ := by
    intro v
    have h1 : ‖C v‖ ^ 2 = (ħ * ω / 2 * ‖v‖) ^ 2 := by
      rw [norm2, c0, c1, norm_neg, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ha.le, mul_pow, mul_pow, mul_pow, norm2 v]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  refine ContinuousLinearMap.opNorm_eq_of_bounds ha.le (fun v => (hn v).le) fun N _ hN => ?_
  have h1 := hN (EuclideanSpace.single 0 1)
  have h2 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
    rw [norm2]; simp
  have h3 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), h2, Real.sqrt_one]
  rw [hn, h3, mul_one, mul_one] at h1
  exact h1

variable {Ω : Type} [MeasurableSpace Ω] {ω : ℝ}
  {M : Model (Fin 2) (EuclideanSpace ℂ (Fin 2)) Ω}

theorem rabi_state (hH : ∀ t, M.Ham t = rabiH M.ħ ω) (h0 : M.ψ 0 = EuclideanSpace.single 0 1)
    {t : ℝ} (ht : t ∈ Icc 0 M.T) : M.ψ t 0 = (Real.cos (ω * t / 2) : ℂ) ∧
      M.ψ t 1 = -(Complex.I * (Real.sin (ω * t / 2) : ℂ)) := by
  have hħ := M.coh.hbar
  have hħ' : (M.ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
  have hc : ContinuousOn M.Ham (Icc 0 M.T) := by
    rw [show M.Ham = fun _ => rabiH M.ħ ω from funext hH]; exact continuousOn_const
  have hd := fun s (hs : s ∈ Icc 0 M.T) => coh_deriv M.coh hc hs
  have hcomp : ∀ i s, s ∈ Icc 0 M.T → HasDerivWithinAt (fun r => M.ψ r i)
      ((-(Complex.I / M.ħ) • M.Ham s (M.ψ s)) i) (Icc 0 M.T) s := by
    intro i s hs
    exact ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hd s hs)
  have d0 : ∀ s ∈ Icc 0 M.T, HasDerivWithinAt (fun r => M.ψ r 0)
      (-(Complex.I * (ω / 2 : ℝ)) * M.ψ s 1) (Icc 0 M.T) s := by
    intro s hs
    refine (hcomp 0 s hs).congr_deriv ?_
    rw [PiLp.smul_apply, hH, (rabi_apply _ _ _).1, smul_eq_mul]
    push_cast; field_simp
  have d1 : ∀ s ∈ Icc 0 M.T, HasDerivWithinAt (fun r => M.ψ r 1)
      (-(Complex.I * (ω / 2 : ℝ)) * M.ψ s 0) (Icc 0 M.T) s := by
    intro s hs
    refine (hcomp 1 s hs).congr_deriv ?_
    rw [PiLp.smul_apply, hH, (rabi_apply _ _ _).2, smul_eq_mul]
    push_cast; field_simp
  have hl : ∀ s : ℝ, HasDerivAt (fun r : ℝ => ω * r / 2) (ω / 2) s := by
    intro s
    refine (((hasDerivAt_id s).const_mul ω).div_const 2).congr_deriv ?_
    rw [mul_one]
  have dc : ∀ s : ℝ, HasDerivWithinAt (fun r : ℝ => (Real.cos (ω * r / 2) : ℂ))
      ((-Real.sin (ω * s / 2) * (ω / 2) : ℝ) : ℂ) (Icc 0 M.T) s := fun s =>
    ((hl s).cos.ofReal_comp).hasDerivWithinAt
  have ds : ∀ s : ℝ, HasDerivWithinAt (fun r : ℝ => (Real.sin (ω * r / 2) : ℂ))
      ((Real.cos (ω * s / 2) * (ω / 2) : ℝ) : ℂ) (Icc 0 M.T) s := fun s =>
    ((hl s).sin.ofReal_comp).hasDerivWithinAt
  have hconst : ∀ g : ℝ → ℂ, (∀ s ∈ Icc 0 M.T, HasDerivWithinAt g 0 (Icc 0 M.T) s) →
      g t = g 0 := by
    intro g hg
    refine constant_of_derivWithin_zero (fun s hs => (hg s hs).differentiableWithinAt)
      (fun s hs => ?_) t ht
    exact (hg s ⟨hs.1, hs.2.le⟩).derivWithin (uniqueDiffOn_Icc M.coh.time s ⟨hs.1, hs.2.le⟩)
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have k1 := hconst (fun r => (Real.cos (ω * r / 2) : ℂ) * M.ψ r 0 +
      Complex.I * (Real.sin (ω * r / 2) : ℂ) * M.ψ r 1) fun s hs => by
    refine (((dc s).mul (d0 s hs)).add (((ds s).const_mul Complex.I).mul (d1 s hs))).congr_deriv ?_
    push_cast
    linear_combination (-(Complex.sin (ω * s / 2)) * (ω / 2) * M.ψ s 0) * hI
  have k2 := hconst (fun r => Complex.I * (Real.sin (ω * r / 2) : ℂ) * M.ψ r 0 +
      (Real.cos (ω * r / 2) : ℂ) * M.ψ r 1) fun s hs => by
    refine ((((ds s).const_mul Complex.I).mul (d0 s hs)).add ((dc s).mul (d1 s hs))).congr_deriv ?_
    push_cast
    linear_combination (-(Complex.sin (ω * s / 2)) * (ω / 2) * M.ψ s 1) * hI
  have z0 : M.ψ 0 0 = 1 := by rw [h0]; simp
  have z1 : M.ψ 0 1 = 0 := by rw [h0]; simp
  simp only [z0, z1, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, Complex.ofReal_one,
    Complex.ofReal_zero, mul_one, add_zero, zero_mul] at k1 k2
  have hcs : (Real.cos (ω * t / 2) : ℂ) ^ 2 + (Real.sin (ω * t / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (ω * t / 2)
  constructor
  · linear_combination (Real.cos (ω * t / 2) : ℂ) * k1 -
      Complex.I * (Real.sin (ω * t / 2) : ℂ) * k2 - M.ψ t 0 * hcs +
      (Real.sin (ω * t / 2) : ℂ) ^ 2 * M.ψ t 0 * hI
  · linear_combination (Real.cos (ω * t / 2) : ℂ) * k2 -
      Complex.I * (Real.sin (ω * t / 2) : ℂ) * k1 - M.ψ t 1 * hcs +
      (Real.sin (ω * t / 2) : ℂ) ^ 2 * M.ψ t 1 * hI

theorem rabi_born (hP : M.R.P = cellP) (hH : ∀ t, M.Ham t = rabiH M.ħ ω)
    (h0 : M.ψ 0 = EuclideanSpace.single 0 1) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    bornW M.R (M.ψ t) 1 = Real.sin (ω * t / 2) ^ 2 := by
  rw [bornW_eq, hP, norm2, cellP_apply, cellP_apply, if_neg (by decide), if_pos rfl,
    (rabi_state hH h0 ht).2, norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, one_mul,
    Real.norm_eq_abs, sq_abs, norm_zero]
  ring

theorem rabi_flux (hP : M.R.P = cellP)
    (hmin : ∀ t ∈ Icc 0 M.T, NonCounterflow (curr M.ħ M.R (M.Ham t) (M.ψ t)) fun c d => M.F c d t)
    (hH : ∀ t, M.Ham t = rabiH M.ħ ω)
    (h0 : M.ψ 0 = EuclideanSpace.single 0 1) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    M.F 1 0 t = max (ω / 2 * Real.sin (ω * t)) 0 := by
  have h1 := noncounter_pos (curr_anti (M.coh.herm t) (M.ψ t)) (hmin t ht)
  have h2 : M.F 1 0 t = posPart' (curr M.ħ M.R (M.Ham t) (M.ψ t)) 1 0 := congrFun (congrFun h1 1) 0
  rw [h2]
  show max (curr M.ħ M.R (M.Ham t) (M.ψ t) 1 0) 0 = _
  congr 1
  have hħ := M.coh.hbar
  obtain ⟨s0, s1⟩ := rabi_state hH h0 ht
  have e : inner ℂ (M.ψ t) (M.R.P 1 (M.Ham t (M.R.P 0 (M.ψ t)))) =
      ((M.ħ * ω / 2 * (Real.cos (ω * t / 2) * Real.sin (ω * t / 2)) : ℝ) : ℂ) * Complex.I := by
    rw [hP, hH, PiLp.inner_apply, Fin.sum_univ_two, cellP_apply, cellP_apply, if_neg (by decide),
      if_pos rfl, (rabi_apply _ _ _).2, cellP_apply, if_pos rfl, s0, s1, inner_zero_right, zero_add,
      RCLike.inner_apply]
    rw [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  unfold curr
  rw [e, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have h3 : Real.sin (ω * t) = 2 * Real.sin (ω * t / 2) * Real.cos (ω * t / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  rw [h3]; field_simp

end Rabi

theorem proof_6_5 : claim_6_5 := by
  refine ⟨fun H _ _ _ ħ T Ham ψ P h hc hP hPi h0 => leak_limit h hc hP hPi h0, ?_⟩
  intro Ω _ ω M hω hT hP hH h0 hmin
  haveI := M.prob
  have hħ := M.coh.hbar
  have hπ := Real.pi_pos
  have hcomm : ∀ t, commInt M.ħ M.Ham (cellP 0) t = ω * t / 2 := by
    intro t
    unfold commInt
    simp only [hH, rabi_comm hħ hω, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
  have hhalf : Real.pi / ω ∈ Icc 0 M.T := by
    rw [hT]; exact ⟨by positivity, by gcongr; linarith⟩
  have hTm : M.T ∈ Icc 0 M.T := ⟨M.coh.time.le, le_rfl⟩
  refine ⟨fun t ht => ⟨rabi_born hP hH h0 ht, hcomm t, rabi_flux hP hmin hH h0 ht⟩, ?_, ?_, ?_, ?_⟩
  · have h1 : Tendsto (fun t : ℝ => Real.sinc (ω * t / 2) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun t : ℝ => Real.sinc (ω * t / 2) ^ 2 :=
        (Real.continuous_sinc.comp (by fun_prop)).pow 2
      have h2 := hc.tendsto 0
      simp only [mul_zero, zero_div, Real.sinc_zero, one_pow] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT M.coh.time] with t ht
    have hne : ω * t / 2 ≠ 0 := by have := ht.1; positivity
    rw [rabi_born hP hH h0 ⟨ht.1.le, ht.2⟩, hcomm, Real.sinc_of_ne_zero hne, div_pow]
  · rw [rabi_born hP hH h0 hTm, hT]
    have : ω * (2 * Real.pi / ω) / 2 = Real.pi := by field_simp
    rw [this, Real.sin_pi]; norm_num
  · refine le_antisymm measureReal_le_one ?_
    have h1 : M.μ.real {w | M.X (Real.pi / ω) w = 1} = 1 := by
      rw [M.born hhalf 1]
      show bornW M.R (M.ψ (Real.pi / ω)) 1 = 1
      rw [rabi_born hP hH h0 hhalf]
      have : ω * (Real.pi / ω) / 2 = Real.pi / 2 := by field_simp
      rw [this, Real.sin_pi_div_two]; norm_num
    rw [← h1]
    refine measureReal_mono fun w hw => ⟨Real.pi / ω, hhalf, ?_⟩
    rw [show M.X (Real.pi / ω) w = 1 from hw]; decide
  · have e1 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    simp only [e1, Finset.sum_singleton]
    have h1 : ∫ s in (0:ℝ)..M.T, M.F 1 0 s =
        ∫ s in (0:ℝ)..M.T, max (ω / 2 * Real.sin (ω * s)) 0 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le M.coh.time.le] at hs
      exact rabi_flux hP hmin hH h0 hs
    have hcont : Continuous fun s : ℝ => max (ω / 2 * Real.sin (ω * s)) 0 := by fun_prop
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.pi / ω)) (hcont.intervalIntegrable (Real.pi / ω) M.T)]
    have i1 : ∫ s in (0:ℝ)..Real.pi / ω, max (ω / 2 * Real.sin (ω * s)) 0 = 1 := by
      have e : ∫ s in (0:ℝ)..Real.pi / ω, max (ω / 2 * Real.sin (ω * s)) 0 =
          ∫ s in (0:ℝ)..Real.pi / ω, ω / 2 * Real.sin (ω * s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hhalf.1] at hs
        refine max_eq_left (mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg hω.le hs.1) ?_))
        have := mul_le_mul_of_nonneg_left hs.2 hω.le
        rwa [mul_div_cancel₀ _ hω.ne'] at this
      have hd : ∀ s ∈ uIcc (0:ℝ) (Real.pi / ω), HasDerivAt (fun r => -Real.cos (ω * r) / 2)
          (ω / 2 * Real.sin (ω * s)) s := by
        intro s _
        have h2 : HasDerivAt (fun r => ω * r) ω s := by
          simpa using (hasDerivAt_id s).const_mul ω
        refine (h2.cos.neg.div_const 2).congr_deriv ?_
        ring
      rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s : ℝ => ω / 2 * Real.sin (ω * s)).intervalIntegrable _ _),
        mul_div_cancel₀ _ hω.ne', Real.cos_pi, mul_zero, Real.cos_zero]
      norm_num
    have i2 : ∫ s in (Real.pi / ω)..M.T, max (ω / 2 * Real.sin (ω * s)) 0 = 0 := by
      have e : ∫ s in (Real.pi / ω)..M.T, max (ω / 2 * Real.sin (ω * s)) 0 =
          ∫ _s in (Real.pi / ω)..M.T, (0:ℝ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hhalf.2] at hs
        refine max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
        have a1 := mul_le_mul_of_nonneg_left hs.1 hω.le
        have a2 := mul_le_mul_of_nonneg_left hs.2 hω.le
        rw [mul_div_cancel₀ _ hω.ne'] at a1
        rw [hT, mul_div_cancel₀ _ hω.ne'] at a2
        have h3 := Real.sin_nonneg_of_nonneg_of_le_pi (x := ω * s - Real.pi) (by linarith)
          (by linarith)
        rw [Real.sin_sub_pi] at h3
        linarith
      rw [e]; simp
    rw [i1, i2, add_zero]

/-! ### Theorem 8.8 -/

theorem agg_zero {C A : Type} [Fintype C] (π : C → A) {M : C → C → ℝ} (h0 : ∀ c d, 0 ≤ M c d)
    {a b : A} (h : agg π M a b = 0) {c d : C} (hc : π c = a) (hd : π d = b) : M c d = 0 := by
  classical
  unfold agg at h
  have hn : ∀ c d, 0 ≤ if π c = a ∧ π d = b then M c d else 0 := by
    intro c d; split_ifs
    · exact h0 c d
    · exact le_rfl
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => Finset.sum_nonneg fun d _ => hn c d).1 h
    c (Finset.mem_univ c)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun d _ => hn c d).1 h1 d (Finset.mem_univ d)
  rwa [if_pos ⟨hc, hd⟩] at h2

theorem agg_congr_block {C A : Type} [Fintype C] (π : C → A) {M N : C → C → ℝ} {a b : A}
    (h : ∀ c d, π c = a → π d = b → M c d = N c d) : agg π M a b = agg π N a b := by
  classical
  unfold agg
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs with hcd
  · exact h c d hcd.1 hcd.2
  · rfl

theorem agg_neg {C A : Type} [Fintype C] (π : C → A) (M : C → C → ℝ) (a b : A) :
    agg π (fun c d => -M c d) a b = -agg π M a b := by
  classical
  unfold agg
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

theorem proof_8_8 : claim_8_8 := by
  intro C A _ π J hJ a b hab
  have hmin := (proof_8_2.1 C A π J hJ a b hab).1
  have n1 : 0 ≤ agg π (posPart' J) a b := agg_nonneg π (fun _ _ => le_max_right _ _) a b
  have n2 : 0 ≤ agg π (posPart' J) b a := agg_nonneg π (fun _ _ => le_max_right _ _) b a
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, hmin, fun G hG => ?_⟩
  · have h1 : agg π (fun c d => |J c d|) a b = |agg π J a b| := by
      unfold Gam at h; linarith
    rcases le_total 0 (agg π J a b) with h2 | h2
    · left
      intro c d hc hd
      have h3 : agg π (fun c d => |J c d| + -J c d) a b = 0 := by
        rw [agg_add π (fun c d => |J c d|) (fun c d => -J c d), agg_neg, h1, abs_of_nonneg h2]; ring
      have h4 := agg_zero π (fun c d => by have := le_abs_self (J c d); linarith) h3 hc hd
      have := abs_nonneg (J c d); linarith
    · right
      intro c d hc hd
      have h3 : agg π (fun c d => |J c d| + J c d) a b = 0 := by
        rw [agg_add π (fun c d => |J c d|) J, h1, abs_of_nonpos h2]; ring
      have h4 := agg_zero π (fun c d => by have := neg_abs_le (J c d); linarith) h3 hc hd
      have := abs_nonneg (J c d); linarith
  · unfold Gam
    rcases h with h | h
    · have h1 : agg π (fun c d => |J c d|) a b = agg π J a b :=
        agg_congr_block π fun c d hc hd => abs_of_nonneg (h c d hc hd)
      have h2 : 0 ≤ agg π J a b := by
        rw [← h1]; exact agg_nonneg π (fun _ _ => abs_nonneg _) a b
      rw [h1, abs_of_nonneg h2]; ring
    · have h1 : agg π (fun c d => |J c d|) a b = -agg π J a b := by
        rw [← agg_neg]
        exact agg_congr_block π fun c d hc hd => abs_of_nonpos (h c d hc hd)
      have h2 : 0 ≤ -agg π J a b := by
        rw [← h1]; exact agg_nonneg π (fun _ _ => abs_nonneg _) a b
      rw [h1, abs_of_nonpos (by linarith)]; ring
  · rw [← hmin]
    rcases mul_eq_zero.1 h with h1 | h1
    · rw [h1]; exact min_eq_left n2
    · rw [h1]; exact min_eq_right n1
  · rw [← hmin] at h
    rcases min_choice (agg π (posPart' J) a b) (agg π (posPart' J) b a) with h1 | h1 <;>
      rw [h1] at h <;> rw [h] <;> simp
  · have := agg_pos π J a b; linarith

end Nightfall.Realization
