import GSShift
import GSPure
import OrderMain

/-! The spectral gap of the parent Hamiltonian (Theorem 11.4) and Proposition 11.2. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

section Fourier
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem fourier_shift (h : Word ι → ℝ) (g u : Word ι) :
    fourier (fun x => h (x + g)) u = chr u g * fourier h u := by
  unfold fourier
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight g) (fun y => chr u g * (h y * chr u y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  show h (x + g) * chr u x = chr u g * (h (x + g) * chr u (x + g))
  rw [chr_add]
  linear_combination (-(h (x + g) * chr u x)) * chr_mul_self u g

theorem shift_energy (h : Word ι → ℝ) (g : Word ι) :
    ∑ u : Word ι, 2 * (1 - chr u g) * fourier h u ^ 2 =
      (Fintype.card (Word ι) : ℝ) * ∑ x, (h (x + g) - h x) ^ 2 := by
  rw [← parseval (fun x => h (x + g) - h x)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : fourier (fun x => h (x + g) - h x) u = (chr u g - 1) * fourier h u := by
    have h2 := fourier_shift h g u
    unfold fourier at h2 ⊢
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [h2, one_mul]
  rw [h1]
  linear_combination (-(fourier h u ^ 2)) * chr_mul_self u g

theorem mem_dual_of_span {C : Code ι} {r : ℕ} {g : Fin r → Word ι}
    (hg : Submodule.span (ZMod 2) (Set.range g) = C) {u : Word ι}
    (h : ∀ i, ∑ j, u j * g i j = 0) : u ∈ dualCode C := by
  let K : Code ι := dualCode (Submodule.span (ZMod 2) {u})
  have hK : C ≤ K := by
    rw [← hg]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    intro c hc
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hc
    have h1 : ∑ j, g i j * (t • u) j = t * ∑ j, u j * g i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, h i, mul_zero]
  intro c hc
  rw [dot_comm]
  exact hK hc u (Submodule.mem_span_singleton_self u)

theorem chr_neg_of_ne {u x : Word ι} (h : ∑ i, u i * x i ≠ 0) : chr u x = -1 := sgn_ne h

theorem sum_dual_const (C : Code ι) (s : ℝ) :
    ∑ u : Word ι, (fourier (uniformLaw C) u) ^ 2 * s =
      (Fintype.card (Word ι) : ℝ) * (s / 2 ^ Module.finrank (ZMod 2) C) := by
  rw [← Finset.sum_mul, parseval]
  have h1 : ∑ y, uniformLaw C y ^ 2 = ((2 : ℝ) ^ Module.finrank (ZMod 2) C)⁻¹ := by
    have h2 : ∀ y, uniformLaw C y ^ 2 =
        ((2 : ℝ) ^ Module.finrank (ZMod 2) C)⁻¹ * uniformLaw C y := by
      intro y
      by_cases hy : y ∈ C
      · rw [uniformLaw_mem hy, pow_two]
      · rw [uniformLaw_off hy]
        ring
    simp only [h2]
    rw [← Finset.mul_sum, (isLaw_uniform C).2, mul_one]
  rw [h1]
  ring

/-- A Poincaré inequality for functions on a code. -/
theorem poincare {C : Code ι} {r : ℕ} {g : Fin r → Word ι}
    (hg : Submodule.span (ZMod 2) (Set.range g) = C) {h : Word ι → ℝ}
    (hh : ∀ x, x ∉ C → h x = 0) :
    2 * (∑ x, h x ^ 2 - (∑ x, h x) ^ 2 / 2 ^ Module.finrank (ZMod 2) C) ≤
      ∑ i, ∑ x, (h (x + g i) - h x) ^ 2 := by
  have key : 4 * (∑ x, h x ^ 2 - (∑ x, h x) ^ 2 / 2 ^ Module.finrank (ZMod 2) C) ≤
      ∑ i, ∑ x, (h (x + g i) - h x) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (card_word_pos (ι := ι))
    have e1 : (Fintype.card (Word ι) : ℝ) *
        (4 * (∑ x, h x ^ 2 - (∑ x, h x) ^ 2 / 2 ^ Module.finrank (ZMod 2) C)) =
        ∑ u : Word ι, 4 * (fourier h u ^ 2 -
          fourier (uniformLaw C) u ^ 2 * (∑ x, h x) ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_dual_const, parseval]
      ring
    have e2 : (Fintype.card (Word ι) : ℝ) * ∑ i, ∑ x, (h (x + g i) - h x) ^ 2 =
        ∑ u : Word ι, ∑ i, 2 * (1 - chr u (g i)) * fourier h u ^ 2 := by
      have h1 : ∑ u : Word ι, ∑ i, 2 * (1 - chr u (g i)) * fourier h u ^ 2 =
          ∑ i, ∑ u : Word ι, 2 * (1 - chr u (g i)) * fourier h u ^ 2 := Finset.sum_comm
      rw [h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (shift_energy h (g i)).symm
    rw [e1, e2]
    refine Finset.sum_le_sum fun u _ => ?_
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ 2 * (1 - chr u (g i)) * fourier h u ^ 2 := fun i _ =>
      mul_nonneg (by linarith [chr_le_one u (g i)]) (sq_nonneg _)
    by_cases hu : u ∈ dualCode C
    · rw [fourier_dual hh hu, fourier_uniform_dual hu]
      refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (by linarith [chr_le_one u (g i)]) (sq_nonneg _))
      ring
    · obtain ⟨i, hi⟩ : ∃ i, ∑ j, u j * g i j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hu (mem_dual_of_span hg hall)
      rw [fourier_uniform_off hu]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn (Finset.mem_univ i))
      rw [chr_neg_of_ne hi]
      ring
  have hS : 0 ≤ ∑ i, ∑ x, (h (x + g i) - h x) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => sq_nonneg _
  linarith

end Fourier

section Gap
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem form_pure (a φ : Word ι → ℂ) :
    (form (pureOp a) φ φ).re = Complex.normSq (form (1 : Op ι) a φ) := by
  have h1 : form (pureOp a) φ φ = star (form (1 : Op ι) a φ) * form (1 : Op ι) a φ := by
    rw [form_one, star_sum, Finset.sum_mul_sum]
    unfold form pureOp
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul', star_star]
    ring
  rw [h1, star_mul_self_re]

theorem form_checkTerm (v : Word ι) (φ : Word ι → ℂ) :
    (form (checkTerm v) φ φ).re = ∑ x, (1 - chr v x) / 2 * Complex.normSq (φ x) := by
  rw [checkTerm_eq, form_diag, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.re_ofReal_mul, star_mul_self_re]

theorem form_shiftTerm {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1)
    {g : Word ι} (hg : g ∈ C) (φ : Word ι → ℂ) :
    (form (shiftTerm C ζ g) φ φ).re =
      (∑ x, Complex.normSq (φ (x + g) - shiftPhase C ζ g x * φ x)) / 2 := by
  have h := form_one_sub_shift g (shiftPhase_unit hζ hg) (s := 1) (by norm_num) φ
  simp only [Complex.ofReal_one, one_smul, one_mul] at h
  exact h

theorem psd_shiftTerm {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1)
    {g : Word ι} (hg : g ∈ C) : psd (shiftTerm C ζ g) := by
  have h := psd_one_sub_shift g (shiftPhase_unit hζ hg) (s := 1) (by norm_num)
  rw [Complex.ofReal_one, one_smul] at h
  exact h

theorem psd_parentH {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {m r : ℕ}
    (P : ParentData C m r) : psd (parentH C ζ P) :=
  psd_add (psd_sum _ _ fun j _ => (effect_check _).1)
    (psd_sum _ _ fun i _ => psd_shiftTerm hζ (P.g_low i).1)

theorem form_parentH {C : Code ι} (ζ : Word ι → ℂ) {m r : ℕ} (P : ParentData C m r)
    (φ : Word ι → ℂ) : (form (parentH C ζ P) φ φ).re =
      ∑ j, (form (checkTerm (P.v j)) φ φ).re + ∑ i, (form (shiftTerm C ζ (P.g i)) φ φ).re := by
  unfold parentH
  rw [form_add_op, form_sum_op, form_sum_op, Complex.add_re, Complex.re_sum, Complex.re_sum]

/-- The untwisted amplitude on the code. -/
noncomputable def untwist (C : Code ι) (ζ φ : Word ι → ℂ) (x : Word ι) : ℂ := by
  classical
  exact if x ∈ C then star (ζ x) * φ x else 0

theorem untwist_mem {C : Code ι} (ζ φ : Word ι → ℂ) {x : Word ι} (hx : x ∈ C) :
    untwist C ζ φ x = star (ζ x) * φ x := by
  simp only [untwist, if_pos hx]

theorem untwist_off {C : Code ι} (ζ φ : Word ι → ℂ) {x : Word ι} (hx : x ∉ C) :
    untwist C ζ φ x = 0 := by
  simp only [untwist, if_neg hx]

theorem normSq_star_mul {z w : ℂ} (hz : ‖z‖ = 1) :
    Complex.normSq (star z * w) = Complex.normSq w := by
  rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (star z), norm_star, hz]
  norm_num

theorem check_part {C : Code ι} {m r : ℕ} (P : ParentData C m r) (ζ φ : Word ι → ℂ)
    (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) :
    ∑ x, Complex.normSq (φ x) - ∑ x, Complex.normSq (untwist C ζ φ x) ≤
      ∑ j, (form (checkTerm (P.v j)) φ φ).re := by
  simp only [form_checkTerm]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (1 - chr (P.v j) x) / 2 * Complex.normSq (φ x) :=
    fun j _ => mul_nonneg (by linarith [chr_le_one (P.v j) x]) (Complex.normSq_nonneg _)
  by_cases hx : x ∈ C
  · rw [untwist_mem ζ φ hx, normSq_star_mul (hζ x hx), sub_self]
    exact Finset.sum_nonneg hnn
  · obtain ⟨j, hj⟩ : ∃ j, ∑ i, P.v j i * x i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 : x ∈ dualCode (dualCode C) := mem_dual_of_span P.v_span fun j => by
        rw [dot_comm]
        exact hall j
      exact hx (mem_code_of_dual fun u hu => by
        rw [dot_comm]
        exact h1 u hu)
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn (Finset.mem_univ j))
    rw [chr_neg_of_ne hj, untwist_off ζ φ hx, map_zero]
    ring

theorem shift_term_ge {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {g : Word ι}
    (hg : g ∈ C) (hm : Meets C g) (φ : Word ι → ℂ) :
    (∑ x, Complex.normSq (untwist C ζ φ (x + g) - untwist C ζ φ x)) / 2 ≤
      (form (shiftTerm C ζ g) φ φ).re := by
  rw [form_shiftTerm hζ hg]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  by_cases hx : x ∈ C
  · have hx' := C.add_mem hx hg
    refine le_of_eq ?_
    rw [untwist_mem ζ φ hx, untwist_mem ζ φ hx', shiftPhase_code hm hx,
      ← normSq_star_mul (w := φ (x + g) - _) (hζ _ hx')]
    congr 1
    linear_combination (star (ζ x) * φ x) * mul_star_of_norm' (hζ _ hx')
  · rw [untwist_off ζ φ hx, untwist_off ζ φ fun h => hx ((C.add_mem_iff_left hg).mp h),
      sub_zero, map_zero]
    exact Complex.normSq_nonneg _

theorem inner_amp (C : Code ι) (ζ φ : Word ι → ℂ) :
    Complex.normSq (form (1 : Op ι) (phaseAmplitude C ζ) φ) =
      Complex.normSq (∑ x, untwist C ζ φ x) / 2 ^ Module.finrank (ZMod 2) C := by
  have h1 : form (1 : Op ι) (phaseAmplitude C ζ) φ =
      (((Real.sqrt (2 ^ Module.finrank (ZMod 2) C))⁻¹ : ℝ) : ℂ) * ∑ x, untwist C ζ φ x := by
    rw [form_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ C
    · rw [untwist_mem ζ φ hx]
      simp only [phaseAmplitude, if_pos hx]
      rw [← Complex.ofReal_inv, star_mul', star_real]
      ring
    · rw [untwist_off ζ φ hx, amp_off ζ hx, star_zero, zero_mul, mul_zero]
  have h2 : Real.sqrt (2 ^ Module.finrank (ZMod 2) C) *
      Real.sqrt (2 ^ Module.finrank (ZMod 2) C) = 2 ^ Module.finrank (ZMod 2) C :=
    Real.mul_self_sqrt (by positivity)
  rw [h1, Complex.normSq_mul, Complex.normSq_ofReal, ← mul_inv, h2]
  ring

/-- The gap inequality `H ≥ 1 - ψ`, as a form. -/
theorem gap_form {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {m r : ℕ}
    (P : ParentData C m r) (φ : Word ι → ℂ) :
    ∑ x, Complex.normSq (φ x) -
      Complex.normSq (form (1 : Op ι) (phaseAmplitude C ζ) φ) ≤
      (form (parentH C ζ P) φ φ).re := by
  rw [form_parentH, inner_amp]
  have h1 := check_part P ζ φ hζ
  have h2 : ∑ i, (∑ x, Complex.normSq (untwist C ζ φ (x + P.g i) - untwist C ζ φ x)) / 2 ≤
      ∑ i, (form (shiftTerm C ζ (P.g i)) φ φ).re :=
    Finset.sum_le_sum fun i _ => shift_term_ge hζ (P.g_low i).1 (P.g_low i).2.2 φ
  have hre := poincare P.g_span (h := fun x => (untwist C ζ φ x).re)
    (fun x hx => by rw [untwist_off ζ φ hx, Complex.zero_re])
  have him := poincare P.g_span (h := fun x => (untwist C ζ φ x).im)
    (fun x hx => by rw [untwist_off ζ φ hx, Complex.zero_im])
  have hn : ∀ z : ℂ, Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [Complex.normSq_apply]
    ring
  have h3 : ∑ i, (∑ x, Complex.normSq (untwist C ζ φ (x + P.g i) - untwist C ζ φ x)) / 2 =
      (∑ i, ∑ x, ((untwist C ζ φ (x + P.g i)).re - (untwist C ζ φ x).re) ^ 2 +
        ∑ i, ∑ x, ((untwist C ζ φ (x + P.g i)).im - (untwist C ζ φ x).im) ^ 2) / 2 := by
    simp only [hn, Complex.sub_re, Complex.sub_im, Finset.sum_add_distrib]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  have h4 : ∑ x, Complex.normSq (untwist C ζ φ x) =
      ∑ x, (untwist C ζ φ x).re ^ 2 + ∑ x, (untwist C ζ φ x).im ^ 2 := by
    simp only [hn, Finset.sum_add_distrib]
  have h5 : Complex.normSq (∑ x, untwist C ζ φ x) =
      (∑ x, (untwist C ζ φ x).re) ^ 2 + (∑ x, (untwist C ζ φ x).im) ^ 2 := by
    rw [hn, Complex.re_sum, Complex.im_sum]
  rw [h3] at h2
  rw [h4] at h1
  rw [h5, add_div]
  linarith

theorem amp_norm {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) :
    form (1 : Op ι) (phaseAmplitude C ζ) (phaseAmplitude C ζ) = 1 := by
  rw [form_one, ← (density_phaseMemory C ζ hζ).2]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem parentH_zero {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {m r : ℕ}
    (P : ParentData C m r) : (parentH C ζ P).mulVec (phaseAmplitude C ζ) = 0 := by
  funext z
  refine psd_kernel (psd_parentH hζ P) (phaseAmplitude C ζ) ?_ z
  rw [form_parentH]
  have h1 : ∀ j, (form (checkTerm (P.v j)) (phaseAmplitude C ζ) (phaseAmplitude C ζ)).re = 0 := by
    intro j
    rw [form_checkTerm]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ C
    · rw [chr_dual (P.v_low j).1 hx, sub_self, zero_div, zero_mul]
    · rw [amp_off ζ hx, map_zero, mul_zero]
  have h2 : ∀ i, (form (shiftTerm C ζ (P.g i)) (phaseAmplitude C ζ) (phaseAmplitude C ζ)).re =
      0 := by
    intro i
    rw [form_shiftTerm hζ (P.g_low i).1]
    simp only [amp_shift hζ (P.g_low i).1 (P.g_low i).2.2, sub_self, map_zero,
      Finset.sum_const_zero, zero_div]
  simp only [h1, h2, Finset.sum_const_zero, add_zero]

theorem one_hermitian (x y : Word ι) : (1 : Op ι) x y = star ((1 : Op ι) y x) := by
  by_cases h : x = y
  · rw [h, Matrix.one_apply_eq, star_one]
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), star_zero]

theorem gap_psd {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {m r : ℕ}
    (P : ParentData C m r) : psd (parentH C ζ P - (1 - phaseMemory C ζ)) := by
  refine psd_iff.mpr ⟨fun x y => ?_, fun φ => ?_⟩
  · simp only [Matrix.sub_apply, star_sub]
    rw [← (psd_parentH hζ P).1 x y, ← one_hermitian x y,
      ← (density_phaseMemory C ζ hζ).1.1 x y]
  · have h := gap_form hζ P φ
    have h1 : (form (phaseMemory C ζ) φ φ).re =
        Complex.normSq (form (1 : Op ι) (phaseAmplitude C ζ) φ) :=
      form_pure (phaseAmplitude C ζ) φ
    rw [form_sub_op, form_sub_op, Complex.sub_re, Complex.sub_re, form_one_re, h1]
    linarith

theorem form_mulVec (M : Op ι) (u v : Word ι → ℂ) :
    form M u v = ∑ x, star (u x) * M.mulVec v x := by
  unfold form
  refine Finset.sum_congr rfl fun x _ => ?_
  show _ = star (u x) * ∑ y, M x y * v y
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem form_eigen {M : Op ι} {φ : Word ι → ℂ} {E : ℂ} (h : M.mulVec φ = E • φ)
    (u : Word ι → ℂ) : form M u φ = E * form (1 : Op ι) u φ := by
  rw [form_mulVec, h, form_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

theorem eigen_dichotomy {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {m r : ℕ}
    (P : ParentData C m r) (E : ℝ) {φ : Word ι → ℂ} (hφ : φ ≠ 0)
    (h : (parentH C ζ P).mulVec φ = (E : ℂ) • φ) :
    (E = 0 ∧ ∃ c : ℂ, φ = c • phaseAmplitude C ζ) ∨ 1 ≤ E := by
  set a := phaseAmplitude C ζ with ha
  set s := form (1 : Op ι) a φ with hs
  have hH := psd_parentH hζ P
  have h0 : (E : ℂ) * s = 0 := by
    rw [hs, ← form_eigen h a, ← form_star hH φ a, form_mulVec, parentH_zero hζ P]
    simp
  have hg := gap_form hζ P φ
  rw [form_eigen h φ, Complex.re_ofReal_mul, form_one_re] at hg
  have hpos : 0 < ∑ x, Complex.normSq (φ x) := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hφ
    exact Finset.sum_pos' (fun x _ => Complex.normSq_nonneg _)
      ⟨x, Finset.mem_univ x, Complex.normSq_pos.mpr hx⟩
  rcases mul_eq_zero.mp h0 with hE | hs0
  · left
    have hE' : E = 0 := Complex.ofReal_eq_zero.mp hE
    refine ⟨hE', s, ?_⟩
    rw [hE', zero_mul] at hg
    have hone : psd (1 : Op ι) := by
      have h2 := (effect_zero (κ := ι)).2
      rwa [sub_zero] at h2
    have hexp : ∑ x, Complex.normSq ((φ + (-s) • a) x) =
        ∑ x, Complex.normSq (φ x) - Complex.normSq s := by
      have e1 : form (1 : Op ι) (φ + (-s) • a) (φ + (-s) • a) =
          form (1 : Op ι) φ φ - star s * s := by
        rw [form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_left,
          form_smul_right, form_smul_right, ← form_star hone a φ, ← hs, amp_norm hζ, star_neg]
        ring
      have e2 := congrArg Complex.re e1
      rw [form_one_re, Complex.sub_re, form_one_re, star_mul_self_re] at e2
      exact e2
    have hle : ∑ x, Complex.normSq ((φ + (-s) • a) x) ≤ 0 := by
      rw [hexp]
      exact hg
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => Complex.normSq_nonneg _).mp
      (le_antisymm hle (Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _))
    funext x
    have h3 := Complex.normSq_eq_zero.mp (hz x (Finset.mem_univ x))
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3
    rw [Pi.smul_apply, smul_eq_mul]
    linear_combination h3
  · right
    have hg' : ∑ x, Complex.normSq (φ x) ≤ E * ∑ x, Complex.normSq (φ x) := by
      have h4 : Complex.normSq (form (1 : Op ι) (phaseAmplitude C ζ) φ) = 0 := by
        rw [← ha, ← hs, hs0, map_zero]
      rw [h4, sub_zero] at hg
      exact hg
    exact le_of_mul_le_mul_right (by rwa [one_mul]) hpos

theorem ParentData.count {C : Code ι} {m r : ℕ} (P : ParentData C m r) :
    m = Module.finrank (ZMod 2) (dualCode C) ∧ r = Module.finrank (ZMod 2) C := by
  constructor
  · have h := finrank_span_eq_card P.v_indep
    rw [P.v_span, Fintype.card_fin] at h
    exact h.symm
  · have h := finrank_span_eq_card P.g_indep
    rw [P.g_span, Fintype.card_fin] at h
    exact h.symm

theorem dualOrder_span (C : Code ι) :
    Submodule.span (ZMod 2) {v | v ∈ dualCode C ∧ wt v ≤ dualOrder C} = dualCode C := by
  refine Nat.sInf_mem
    (s := {w | Submodule.span (ZMod 2) {v | v ∈ dualCode C ∧ wt v ≤ w} = dualCode C}) ?_
  refine ⟨Fintype.card ι, le_antisymm (Submodule.span_le.mpr fun c hc => hc.1) ?_⟩
  exact fun c hc => Submodule.subset_span ⟨hc, Finset.card_le_univ _⟩

theorem exists_parentData {C : Code ι} (hR : Reached C) :
    Nonempty (ParentData C (Module.finrank (ZMod 2) (dualCode C))
      (Module.finrank (ZMod 2) C)) := by
  obtain ⟨v, hv, hvi, hvs⟩ := exists_basis_in (dualCode C) _ (dualOrder_span C)
  obtain ⟨g, hg, hgi, hgs⟩ := exists_basis_in C _ hR
  exact ⟨⟨v, g, hv, hvi, hvs, hg, hgi, hgs⟩⟩

theorem actsOn_check (v : Word ι) : ActsOn (diffSites v 0) (checkTerm v) :=
  ⟨_, checkTerm_lift v⟩

theorem actsOn_shift (C : Code ι) (ζ : Word ι → ℂ) (g : Word ι) :
    ActsOn (diffSites g 0) (shiftTerm C ζ g) :=
  ⟨(2 : ℂ) • shiftEffect C ζ g, by rw [shiftTerm_lift, lift_smul]⟩

theorem shift_unitary {g : Word ι} {Δ : Word ι → ℂ} (hΔ : ∀ x, star (Δ x) * Δ x = 1) :
    (phShift g Δ).conjTranspose * phShift g Δ = 1 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (x + g)]
  · rw [Matrix.conjTranspose_apply]
    unfold phShift
    rw [if_pos rfl]
    by_cases h : x = y
    · subst h
      rw [if_pos rfl, Matrix.one_apply_eq, hΔ]
    · rw [if_neg fun h' => h (add_right_cancel h'), Matrix.one_apply_ne h, mul_zero]
  · intro z _ hz
    rw [Matrix.conjTranspose_apply]
    unfold phShift
    rw [if_neg hz, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem check_comm {C : Code ι} (ζ : Word ι → ℂ) {g v : Word ι} (hg : g ∈ C)
    (hv : v ∈ dualCode C) :
    checkOp v * twistedShift C ζ g = twistedShift C ζ g * checkOp v := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single y, Finset.sum_eq_single x]
  · unfold checkOp twistedShift phShift
    rw [if_pos rfl, if_pos rfl]
    by_cases h : y = x + g
    · rw [if_pos h, h, signChar_eq, signChar_eq, chr_add, chr_dual hv hg, mul_one]
      ring
    · rw [if_neg h, mul_zero, zero_mul]
  · intro z _ hz
    unfold checkOp
    rw [if_neg hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    unfold checkOp
    rw [if_neg (Ne.symm hz), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Gap

theorem localSymmetries : claimLocalSymmetries := by
  intro ι _ _ C ζ hζ g hg hm
  have hu := shift_unitary (g := g) (shiftPhase_unit hζ hg)
  refine ⟨fun c hc y => ?_, mul_eq_one_comm.mp hu, hu, ⟨_, twistedShift_lift C ζ g⟩,
    twisted_mulVec hζ hg hm, fun v hv => ⟨check_mulVec ζ hv, check_comm ζ hg hv⟩,
    fun x hx y _ => ?_⟩
  · unfold twistedShift phShift
    rw [shiftPhase_code hm hc]
  · unfold twistedShift phShift
    rw [shiftPhase_code hm hx]
    by_cases h : y = x + g
    · rw [if_pos h, if_pos h, h, mul_one]
    · rw [if_neg h, if_neg h, mul_zero, zero_mul]

theorem parentGap : claimParentGap := by
  intro ι _ _ C _ hR
  refine ⟨⟨_, _, finrank_dual C, rfl, exists_parentData hR⟩, fun ζ hζ m r P => ?_⟩
  refine ⟨?_, fun j => ⟨(effect_check _).1, _, ?_, actsOn_check _⟩,
    fun i => ⟨psd_shiftTerm hζ (P.g_low i).1, _, ?_, actsOn_shift C ζ _⟩,
    parentH_zero hζ P, gap_psd hζ P, fun E φ hφ h => eigen_dichotomy hζ P E hφ h⟩
  · rw [P.count.1, P.count.2, finrank_dual]
  · exact (P.v_low j).2.trans (le_max_left _ _)
  · exact (P.g_low i).2.1.trans (le_max_right _ _)

end Nightfall.GeometryOfStatistics
