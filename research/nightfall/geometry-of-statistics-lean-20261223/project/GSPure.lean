import GSOps


/-! Trace distance to a pure state, and the trace-norm formula. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem norm_sum_star_mul_sq {α : Type*} [Fintype α] (a b : α → ℂ) :
    ‖∑ k, star (a k) * b k‖ ^ 2 ≤ (∑ k, ‖a k‖ ^ 2) * ∑ k, ‖b k‖ ^ 2 := by
  have h1 : ‖∑ k, star (a k) * b k‖ ≤ ∑ k, ‖a k‖ * ‖b k‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [norm_mul, norm_star]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Cauchy–Schwarz for a positive form. -/
theorem psd_cauchy {E : Op κ} (hE : psd E) (u v : Word κ → ℂ) :
    ‖form E u v‖ ^ 2 ≤ (form E u u).re * (form E v v).re := by
  obtain ⟨w, hw⟩ := psd_decomp hE
  let c : (Word κ → ℂ) → Word κ → ℂ := fun u k => ∑ x, star (w k x) * u x
  have hf : ∀ u v, form E u v = ∑ k, star (c u k) * c v k := by
    intro u v
    unfold form
    simp only [hw, Finset.mul_sum, Finset.sum_mul]
    have h1 : ∀ x, ∑ y, ∑ k, star (u x) * (w k x * star (w k y)) * v y =
        ∑ k, ∑ y, star (u x) * (w k x * star (w k y)) * v y := fun x => Finset.sum_comm
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c, star_sum]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul', star_star]
    ring
  have hd : ∀ u, (form E u u).re = ∑ k, ‖c u k‖ ^ 2 := by
    intro u
    rw [hf, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [star_mul_self_re, Complex.normSq_eq_norm_sq]
  rw [hf, hd, hd]
  exact norm_sum_star_mul_sq _ _

/-- The numerical core of the pure-state bound. -/
theorem effect_numbers {P m e q B : ℝ} (hP : 0 ≤ P) (hm : 0 ≤ m) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hq0 : 0 ≤ q) (hqB : q ≤ B) (h1 : m ^ 2 ≤ e * q) (h2 : m ^ 2 ≤ (1 - e) * (B - q)) :
    2 * P * m + (q - B * e) ≤ Real.sqrt ((P ^ 2 + B) * B) := by
  have hB : 0 ≤ B := hq0.trans hqB
  rcases hB.eq_or_lt with h0 | hB
  · subst h0
    have hq : q = 0 := le_antisymm hqB hq0
    subst hq
    have hm0 : m = 0 := by nlinarith
    subst hm0
    simp
  refine Real.le_sqrt_of_sq_le ?_
  -- the squared slack
  have hkey : 4 * m ^ 2 * B + (q - B * e) ^ 2 ≤ B ^ 2 := by
    by_cases hs : q + B * e ≤ B
    · have : 4 * m ^ 2 * B + (q - B * e) ^ 2 ≤ (q + B * e) ^ 2 := by nlinarith
      refine this.trans (pow_le_pow_left₀ (by positivity) hs 2)
    · have h3 : 4 * m ^ 2 * B + (q - B * e) ^ 2 ≤ ((B - q) + B * (1 - e)) ^ 2 := by nlinarith
      refine h3.trans (pow_le_pow_left₀ ?_ (by linarith [not_le.mp hs]) 2)
      have : 0 ≤ B * (1 - e) := mul_nonneg hB.le (by linarith)
      linarith
  -- Cauchy–Schwarz in the plane, cleared of denominators
  have hcs : B * (2 * P * m + (q - B * e)) ^ 2 ≤
      (P ^ 2 + B) * (4 * m ^ 2 * B + (q - B * e) ^ 2) := by
    nlinarith [sq_nonneg (P * (q - B * e) - 2 * m * B)]
  have h4 : B * (2 * P * m + (q - B * e)) ^ 2 ≤ B * ((P ^ 2 + B) * B) := by
    refine hcs.trans ((mul_le_mul_of_nonneg_left hkey (by positivity)).trans (le_of_eq ?_))
    ring
  exact le_of_mul_le_mul_left h4 hB

theorem form_sub_left (M : Op κ) (u u' v : Word κ → ℂ) :
    form M (u - u') v = form M u v - form M u' v := by
  simp only [form, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]

theorem effect_vector {E : Op κ} (hE : Effect E) {a : Word κ → ℂ}
    (ha : form (1 : Op κ) a a = 1) (w : Word κ → ℂ) :
    (form E w w).re - (form (1 : Op κ) w w).re * (form E a a).re ≤
      Real.sqrt ((form (1 : Op κ) w w).re *
        ((form (1 : Op κ) w w).re - ‖form (1 : Op κ) a w‖ ^ 2)) := by
  have hone : psd (1 : Op κ) := by
    have h := psd_add hE.1 hE.2
    rwa [add_sub_cancel] at h
  set s := form (1 : Op κ) a w with hs
  obtain ⟨b, hb⟩ : ∃ b : Word κ → ℂ, b = w + (-s) • a := ⟨_, rfl⟩
  have hw : w = s • a + b := by
    funext x
    simp only [hb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hab : form (1 : Op κ) a b = 0 := by
    simp only [hb, form_add_right, form_smul_right, ha, ← hs]
    ring
  have hba : form (1 : Op κ) b a = 0 := by
    rw [← form_star hone, hab, star_zero]
  have hexp : ∀ {M : Op κ}, psd M → (form M w w).re =
      ‖s‖ ^ 2 * (form M a a).re + 2 * (star s * form M a b).re + (form M b b).re := by
    intro M hM
    have h1 : form M w w = star s * s * form M a a + star s * form M a b +
        star (star s * form M a b) + form M b b := by
      conv_lhs => rw [hw]
      rw [form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_left,
        form_smul_right, form_smul_right, ← form_star hM a b, star_mul', star_star]
      ring
    have h2 : star s * s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [h1, h2]
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
    ring
  set B := (form (1 : Op κ) b b).re with hB
  set q := (form E b b).re with hq
  set e := (form E a a).re with he
  have hW : (form (1 : Op κ) w w).re = ‖s‖ ^ 2 + B := by
    rw [hexp hone, ha, hab, mul_zero, Complex.one_re, Complex.zero_re]
    ring
  have hEa : (form (1 - E) a a).re = 1 - e := by
    rw [form_sub_op, ha, Complex.sub_re, Complex.one_re]
  have hEb : (form (1 - E) b b).re = B - q := by
    rw [form_sub_op, Complex.sub_re]
  have hEab : ‖form (1 - E) a b‖ = ‖form E a b‖ := by
    rw [form_sub_op, hab, zero_sub, norm_neg]
  have h1 := psd_cauchy hE.1 a b
  have h2 := psd_cauchy hE.2 a b
  rw [hEa, hEb, hEab] at h2
  have p1 : 0 ≤ e := hE.1.2 a
  have p2 : 0 ≤ 1 - e := by
    rw [← hEa]
    exact hE.2.2 a
  have p3 : 0 ≤ q := hE.1.2 b
  have p4 : 0 ≤ B - q := by
    rw [← hEb]
    exact hE.2.2 b
  have hmain := effect_numbers (norm_nonneg s) (norm_nonneg (form E a b)) p1 (by linarith)
    p3 (by linarith) h1 h2
  have hcross : (star s * form E a b).re ≤ ‖s‖ * ‖form E a b‖ := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_star]
  rw [hexp hE.1, hW]
  have e1 : (‖s‖ ^ 2 + B) * (‖s‖ ^ 2 + B - ‖s‖ ^ 2) = (‖s‖ ^ 2 + B) * B := by ring
  rw [e1]
  refine le_trans ?_ hmain
  nlinarith [hcross]

/-- Trace distance to a pure state is at most the root of the infidelity. -/
theorem traceDist_pure {N : Op κ} (hN : density N) {a : Word κ → ℂ}
    (ha : form (1 : Op κ) a a = 1) :
    traceDist N (pureOp a) ≤ Real.sqrt (1 - (expect N (pureOp a)).re) := by
  obtain ⟨w, hw⟩ := psd_decomp hN.1
  let p : Word κ → ℝ := fun k => (form (1 : Op κ) (w k) (w k)).re
  let f : Word κ → ℝ := fun k => p k - ‖form (1 : Op κ) a (w k)‖ ^ 2
  have hone : psd (1 : Op κ) := by
    have h := effect_zero (κ := κ)
    have h2 := h.2
    rwa [sub_zero] at h2
  have hp : ∀ k, 0 ≤ p k := fun k => hone.2 (w k)
  have hf : ∀ k, 0 ≤ f k := by
    intro k
    have h := psd_cauchy hone a (w k)
    rw [ha, Complex.one_re, one_mul] at h
    exact sub_nonneg.mpr h
  have hsum : ∑ k, p k = 1 := by
    rw [← Complex.re_sum, ← expect_decomp 1 hw, expect_one, hN.2, Complex.one_re]
  have hfid : (expect N (pureOp a)).re = ∑ k, ‖form (1 : Op κ) a (w k)‖ ^ 2 := by
    rw [expect_comm, expect_decomp _ hw, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : form (pureOp a) (w k) (w k) =
        star (form (1 : Op κ) a (w k)) * form (1 : Op κ) a (w k) := by
      rw [form_one, star_sum, Finset.sum_mul_sum]
      unfold form pureOp
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul', star_star]
      ring
    rw [h1, star_mul_self_re, Complex.normSq_eq_norm_sq]
  have hfsum : ∑ k, f k = 1 - (expect N (pureOp a)).re := by
    rw [hfid, ← hsum, ← Finset.sum_sub_distrib]
  refine traceDist_le fun E hE => ?_
  rw [expect_sub_right, expect_decomp E hw, expect_pure, Complex.sub_re, Complex.re_sum]
  have h1 : ∑ k, (form E (w k) (w k)).re - (form E a a).re =
      ∑ k, ((form E (w k) (w k)).re - p k * (form E a a).re) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [h1]
  refine (Finset.sum_le_sum fun k _ => effect_vector hE ha (w k)).trans ?_
  have h2 : ∀ k, Real.sqrt (p k * f k) = Real.sqrt (p k) * Real.sqrt (f k) :=
    fun k => Real.sqrt_mul (hp k) _
  have h3 : (∑ k, Real.sqrt (p k * f k)) ^ 2 ≤ 1 - (expect N (pureOp a)).re := by
    simp only [h2]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
    simp only [Real.sq_sqrt (hp _), Real.sq_sqrt (hf _)]
    rw [hsum, hfsum, one_mul]
  exact Real.le_sqrt_of_sq_le h3

/-! ### The trace-norm formula -/

theorem traceDistance : claimTraceDistance := by
  intro ι _ _ M N hM hN h
  let ev := h.eigenvalues
  let b : Word ι → Word ι → ℂ := fun k x => (h.eigenvectorBasis k) x
  have hent : ∀ x y, (M - N) x y = ∑ k, (ev k : ℂ) * (b k x * star (b k y)) :=
    spectral_entries h
  have horth : ∀ k l, form (1 : Op ι) (b k) (b l) = if k = l then 1 else 0 := by
    intro k l
    rw [form_one]
    exact eigen_orthonormal h k l
  have hexp : ∀ E : Op ι, (expect E (M - N)).re = ∑ k, ev k * (form E (b k) (b k)).re := by
    intro E
    have h1 : expect E (M - N) = ∑ k, (ev k : ℂ) * form E (b k) (b k) := by
      unfold expect form
      simp only [hent, Finset.mul_sum]
      have h1 : ∀ x, ∑ y, ∑ k, E x y * ((ev k : ℂ) * (b k y * star (b k x))) =
          ∑ k, ∑ y, (ev k : ℂ) * (star (b k x) * E x y * b k y) := by
        intro x
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by ring
      simp only [h1]
      exact Finset.sum_comm
    rw [h1, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => Complex.re_ofReal_mul _ _
  have hzero : ∑ k, ev k = 0 := by
    have h1 := hexp 1
    simp only [horth, if_true, Complex.one_re, mul_one] at h1
    rw [← h1, expect_sub_right, expect_one, expect_one, hM.2, hN.2, sub_self, Complex.zero_re]
  have hhalf : (∑ k, |ev k|) / 2 = ∑ k, max (ev k) 0 := by
    have h1 : ∀ k, max (ev k) 0 = (|ev k| + ev k) / 2 := by
      intro k
      rcases le_total 0 (ev k) with h0 | h0
      · rw [max_eq_left h0, abs_of_nonneg h0]
        ring
      · rw [max_eq_right h0, abs_of_nonpos h0]
        ring
    simp only [h1]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hzero, add_zero]
  show traceDist M N = (∑ k, |ev k|) / 2
  rw [hhalf]
  refine le_antisymm (traceDist_le fun E hE => ?_) ?_
  · rw [hexp]
    refine Finset.sum_le_sum fun k _ => ?_
    have h0 : 0 ≤ (form E (b k) (b k)).re := hE.1.2 _
    have h1 : (form E (b k) (b k)).re ≤ 1 := by
      have h2 : 0 ≤ (form (1 - E) (b k) (b k)).re := hE.2.2 _
      rw [form_sub_op, horth, if_pos rfl, Complex.sub_re, Complex.one_re] at h2
      linarith
    rcases le_total 0 (ev k) with h2 | h2
    · rw [max_eq_left h2]
      nlinarith
    · rw [max_eq_right h2]
      nlinarith
  · -- the projector onto the positive part
    let c : Word ι → ℂ := fun k => if 0 ≤ ev k then 1 else 0
    let E : Op ι := ∑ k, c k • pureOp (b k)
    have hres : (1 : Op ι) = ∑ k, pureOp (b k) := by
      have h1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
      ext x y
      rw [← h1, Matrix.mul_apply, Matrix.sum_apply]
      rfl
    have hsm : ∀ (d : Word ι → ℂ), (∀ k, d k = 0 ∨ d k = 1) →
        psd (∑ k, d k • pureOp (b k)) := by
      intro d hd
      refine psd_sum _ _ fun k _ => ?_
      rcases hd k with h0 | h0
      · rw [h0, zero_smul]
        exact psd_zero
      · rw [h0, one_smul]
        exact psd_pure _
    have hE : Effect E := by
      refine ⟨hsm c fun k => ?_, ?_⟩
      · by_cases h0 : 0 ≤ ev k
        · exact Or.inr (if_pos h0)
        · exact Or.inl (if_neg h0)
      · have h1 : 1 - E = ∑ k, (1 - c k) • pureOp (b k) := by
          simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
          rw [← hres]
        rw [h1]
        refine hsm (fun k => 1 - c k) fun k => ?_
        by_cases h0 : 0 ≤ ev k
        · left
          simp only [c, if_pos h0, sub_self]
        · right
          simp only [c, if_neg h0, sub_zero]
    refine le_trans (le_of_eq ?_) (le_traceDist hM hN hE)
    rw [hexp]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : form E (b k) (b k) = c k := by
      have h2 : ∀ l, form (pureOp (b l)) (b k) (b k) = if l = k then 1 else 0 := by
        intro l
        have h3 : form (pureOp (b l)) (b k) (b k) =
            form (1 : Op ι) (b k) (b l) * form (1 : Op ι) (b l) (b k) := by
          rw [form_one, form_one, Finset.sum_mul_sum]
          unfold form pureOp
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        rw [h3, horth, horth]
        by_cases hkl : l = k
        · rw [if_pos hkl, if_pos hkl.symm, mul_one]
        · rw [if_neg hkl, mul_zero]
      simp only [E, form_sum_op, form_smul_op, h2, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [h1]
    rcases le_total 0 (ev k) with h2 | h2
    · simp only [c, if_pos h2, Complex.one_re, mul_one, max_eq_left h2]
    · rcases h2.eq_or_lt with h3 | h3
      · simp [h3]
      · simp only [c, if_neg (not_le.mpr h3), Complex.zero_re, mul_zero, max_eq_right h2]

end Nightfall.GeometryOfStatistics
