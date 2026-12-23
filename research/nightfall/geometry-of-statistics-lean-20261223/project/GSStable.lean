import GSGap
import GSExactMain

/-! Stability, thresholds and recovery (Theorems 12.1 and 12.2, Proposition 12.4). -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

section Stable
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem form_checkTerm_amp {C : Code ι} (ζ : Word ι → ℂ) {v : Word ι} (hv : v ∈ dualCode C) :
    (form (checkTerm v) (phaseAmplitude C ζ) (phaseAmplitude C ζ)).re = 0 := by
  rw [form_checkTerm]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ C
  · rw [chr_dual hv hx, sub_self, zero_div, zero_mul]
  · rw [amp_off ζ hx, map_zero, mul_zero]

theorem form_shiftTerm_amp {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1)
    {g : Word ι} (hg : g ∈ C) (hm : Meets C g) :
    (form (shiftTerm C ζ g) (phaseAmplitude C ζ) (phaseAmplitude C ζ)).re = 0 := by
  rw [form_shiftTerm hζ hg]
  simp only [amp_shift hζ hg hm, sub_self, map_zero, Finset.sum_const_zero, zero_div]

/-- The energy bounds the infidelity. -/
theorem infidelity_le {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {m r : ℕ}
    (P : ParentData C m r) {N : Op ι} (hN : density N) :
    1 - fidelity C ζ N ≤ ∑ j, (expect (checkTerm (P.v j)) N).re +
      ∑ i, (expect (shiftTerm C ζ (P.g i)) N).re := by
  have h := expect_nonneg (gap_psd hζ P) hN.1
  rw [expect_sub, expect_sub, expect_one, hN.2, expect_comm (phaseMemory C ζ)] at h
  unfold parentH at h
  rw [expect_add, expect_sum, expect_sum] at h
  simp only [Complex.sub_re, Complex.add_re, Complex.re_sum, Complex.one_re] at h
  unfold fidelity
  linarith

/-- A local effect with zero expectation in `M` is small in every locally close state. -/
theorem local_effect_le {M N : Op ι} (hM : density M) (hN : density N) {A : Finset ι} {k : ℕ}
    (hA : A.card ≤ k) {E : Op A} (hE : Effect E) (h0 : (expect (lift A E) M).re = 0) :
    (expect (lift A E) N).re ≤ localDist k N M := by
  refine le_trans ?_ (le_localDist hN hM hA)
  have h := le_traceDist (density_marginal hN A) (density_marginal hM A) hE
  rw [expect_sub_right, ← expect_lift, ← expect_lift, Complex.sub_re, h0, sub_zero] at h
  exact h

theorem expect_memory (M : Op ι) (C : Code ι) (ζ : Word ι → ℂ) :
    expect M (phaseMemory C ζ) = form M (phaseAmplitude C ζ) (phaseAmplitude C ζ) :=
  expect_pure M _

theorem check_le {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {v : Word ι}
    (hv : v ∈ dualCode C) {k : ℕ} (hk : wt v ≤ k) {N : Op ι} (hN : density N) :
    (expect (checkTerm v) N).re ≤ localDist k N (phaseMemory C ζ) := by
  rw [checkTerm_lift v]
  refine local_effect_le (density_phaseMemory C ζ hζ) hN hk (effect_check _) ?_
  rw [← checkTerm_lift v, expect_memory]
  exact form_checkTerm_amp ζ hv

theorem shift_le {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {g : Word ι}
    (hg : g ∈ C) (hm : Meets C g) {k : ℕ} (hk : wt g ≤ k) {N : Op ι} (hN : density N) :
    (expect (shiftTerm C ζ g) N).re ≤ 2 * localDist k N (phaseMemory C ζ) := by
  have h2 : ∀ M : Op ι, (expect (shiftTerm C ζ g) M).re =
      2 * (expect (lift (diffSites g 0) (shiftEffect C ζ g)) M).re := by
    intro M
    rw [shiftTerm_lift, expect_smul]
    have h3 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h3, Complex.re_ofReal_mul]
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine local_effect_le (density_phaseMemory C ζ hζ) hN hk (effect_shiftEffect hζ hg) ?_
  have h4 := h2 (phaseMemory C ζ)
  rw [expect_memory, form_shiftTerm_amp hζ hg hm] at h4
  linarith

theorem stable_fidelity {C : Code ι} (hR : Reached C) {k : ℕ}
    (hk : max (dualOrder C) (spanWeight C) ≤ k) {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1)
    {N : Op ι} (hN : density N) :
    1 - fidelity C ζ N ≤ ((Fintype.card ι : ℝ) + Module.finrank (ZMod 2) C) *
      localDist k N (phaseMemory C ζ) := by
  obtain ⟨P⟩ := exists_parentData hR
  refine (infidelity_le hζ P hN).trans ?_
  have h1 : ∑ j, (expect (checkTerm (P.v j)) N).re ≤
      ∑ _j : Fin (Module.finrank (ZMod 2) (dualCode C)),
        localDist k N (phaseMemory C ζ) :=
    Finset.sum_le_sum fun j _ => check_le hζ (P.v_low j).1
      ((P.v_low j).2.trans ((le_max_left _ _).trans hk)) hN
  have h2 : ∑ i, (expect (shiftTerm C ζ (P.g i)) N).re ≤
      ∑ _i : Fin (Module.finrank (ZMod 2) C), 2 * localDist k N (phaseMemory C ζ) :=
    Finset.sum_le_sum fun i _ => shift_le hζ (P.g_low i).1 (P.g_low i).2.2
      ((P.g_low i).2.1.trans ((le_max_right _ _).trans hk)) hN
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  have h3 : (Fintype.card ι : ℝ) = Module.finrank (ZMod 2) (dualCode C) +
      Module.finrank (ZMod 2) C := by
    exact_mod_cast (finrank_dual C).symm
  rw [h3]
  linarith

theorem stable_distance {C : Code ι} (hR : Reached C) {k : ℕ}
    (hk : max (dualOrder C) (spanWeight C) ≤ k) {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1)
    {N : Op ι} (hN : density N) :
    traceDist N (phaseMemory C ζ) ≤ Real.sqrt
      (((Fintype.card ι : ℝ) + Module.finrank (ZMod 2) C) *
        localDist k N (phaseMemory C ζ)) := by
  refine (traceDist_pure hN (amp_norm hζ)).trans (Real.sqrt_le_sqrt ?_)
  exact stable_fidelity hR hk hζ hN

/-! ### Orthogonal competitors below the threshold -/

theorem agreement_of_entries {k : ℕ} {M N : Op ι}
    (h : ∀ A : Finset ι, A.card ≤ k → ∀ x y, outsideEq A x y → M x y = N x y) :
    marginalAgreement k M N := by
  classical
  intro A hA
  ext p q
  unfold marginal
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : restrictWord A x = p ∧ restrictWord A y = q ∧ outsideEq A x y
  · rw [if_pos h1, if_pos h1, h A hA x y h1.2.2]
  · rw [if_neg h1, if_neg h1]

theorem chi_eq (u x : Word ι) : chi u x = ((chr u x : ℝ) : ℂ) := signChar_eq u x

theorem amp_sq {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) (x : Word ι) :
    star (phaseAmplitude C ζ x) * phaseAmplitude C ζ x = ((uniformLaw C x : ℝ) : ℂ) := by
  by_cases hx : x ∈ C
  · rw [mul_comm, amplitude_mul_star C ζ hζ hx, uniformLaw_mem hx]
    push_cast
    rfl
  · rw [amp_off ζ hx, uniformLaw_off hx, mul_zero, Complex.ofReal_zero]

theorem twin_orthogonal {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {k : ℕ}
    (hk : k < spanWeight C) :
    ∃ ζ' : Word ι → ℂ, (∀ c ∈ C, ‖ζ' c‖ = 1) ∧
      expect (phaseMemory C ζ) (phaseMemory C ζ') = 0 ∧
      marginalAgreement k (phaseMemory C ζ) (phaseMemory C ζ') := by
  obtain ⟨c₀, hc₀, hc₀E⟩ := SetLike.exists_of_lt (low_lt hk)
  obtain ⟨u, hu, hne⟩ := exists_sep (low C k) hc₀E
  have hud : u ∉ dualCode C := fun h => hne (h c₀ hc₀)
  refine ⟨fun y => ζ y * chi u y, fun c hc => ?_, ?_, agreement_of_entries ?_⟩
  · show ‖ζ c * chi u c‖ = 1
    rw [norm_mul, hζ c hc, norm_chi, one_mul]
  · have h1 : ∑ y, star (phaseAmplitude C ζ y) *
        phaseAmplitude C (fun y => ζ y * chi u y) y = 0 := by
      have h2 := fourier_uniform_off (C := C) hud
      unfold fourier at h2
      have h3 : ∀ y, star (phaseAmplitude C ζ y) *
          phaseAmplitude C (fun y => ζ y * chi u y) y =
          ((uniformLaw C y * chr u y : ℝ) : ℂ) := by
        intro y
        rw [phaseAmplitude_twist, ← mul_assoc, amp_sq hζ, chi_eq, Complex.ofReal_mul]
      simp only [h3]
      rw [← Complex.ofReal_sum, h2, Complex.ofReal_zero]
    have h4 : expect (phaseMemory C ζ) (phaseMemory C fun y => ζ y * chi u y) =
        (∑ x, phaseAmplitude C ζ x * star (phaseAmplitude C (fun y => ζ y * chi u y) x)) *
        ∑ y, star (phaseAmplitude C ζ y) * phaseAmplitude C (fun y => ζ y * chi u y) y := by
      rw [Finset.sum_mul_sum]
      unfold expect phaseMemory
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h4, h1, mul_zero]
  · intro A hA x y hxy
    simp only [phaseMemory, phaseAmplitude_twist]
    by_cases hx : x ∈ C
    · by_cases hy : y ∈ C
      · have h0 := hu (x - y) (mem_low (C.sub_mem hx hy)
          ((wt_le_card A fun i hi => by
            rw [Pi.sub_apply, hxy i hi, sub_self]).trans hA))
        have hdot : ∑ i, u i * x i = ∑ i, u i * y i := by
          simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at h0
          exact sub_eq_zero.mp h0
        have hchi : chi u x = chi u y := by
          unfold chi
          rw [hdot]
        rw [hchi, star_mul']
        linear_combination (-(phaseAmplitude C ζ x * star (phaseAmplitude C ζ y))) *
          chi_mul_star u y
      · rw [amp_off ζ hy]
        simp
    · rw [amp_off ζ hx]
      simp

/-- The constant amplitude moved off the code by `x₀`. -/
noncomputable def movedAmp (C : Code ι) (x₀ x : Word ι) : ℂ :=
  phaseAmplitude C (fun _ => 1) (x + x₀)

theorem density_moved (C : Code ι) (x₀ : Word ι) : density (pureOp (movedAmp C x₀)) := by
  refine ⟨psd_pure _, ?_⟩
  rw [← (density_phaseMemory C (fun _ => 1) fun _ _ => norm_one).2]
  exact Equiv.sum_comp (Equiv.addRight x₀) (fun x => phaseMemory C (fun _ => 1) x x)

theorem moved_agreement {C : Code ι} {x₀ : Word ι} {k : ℕ}
    (h : ∀ A : Finset ι, A.card ≤ k → ∃ c ∈ C, ∀ i ∈ A, x₀ i = c i) :
    marginalAgreement k (phaseMemory C (fun _ => 1)) (pureOp (movedAmp C x₀)) := by
  classical
  intro A hA
  obtain ⟨c, hc, hcA⟩ := h A hA
  have hw : ∀ i ∈ A, (x₀ + c) i = 0 := by
    intro i hi
    rw [Pi.add_apply, hcA i hi, z2_add_self]
  have hamp : ∀ x, movedAmp C x₀ x = phaseAmplitude C (fun _ => 1) (x + (x₀ + c)) := by
    intro x
    unfold movedAmp
    rw [← constAmplitude_shift hc (x + x₀), add_assoc]
  have hres : ∀ x : Word ι, restrictWord A (x + (x₀ + c)) = restrictWord A x := by
    intro x
    funext i
    show x i + (x₀ + c) i = x i
    rw [hw i i.2, add_zero]
  have hout : ∀ x y : Word ι, outsideEq A (x + (x₀ + c)) (y + (x₀ + c)) ↔ outsideEq A x y := by
    intro x y
    simp only [outsideEq, Pi.add_apply, add_left_inj]
  ext p q
  unfold marginal
  rw [← Equiv.sum_comp (Equiv.addRight (x₀ + c))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (x₀ + c))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight, hres, hout, pureOp, hamp, phaseMemory]

theorem twist_pure (t : ι → ℂ) (b : Word ι → ℂ) :
    twist t (pureOp b) = pureOp fun x => localPhase t x * b x := by
  ext x y
  simp only [twist, pureOp, star_mul']
  ring

theorem carries_competitor {C : Code ι} (hR : Reached C) (h : Carries322 C) {ζ : Word ι → ℂ}
    (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) :
    ∃ a : Word ι → ℂ, density (pureOp a) ∧ expect (phaseMemory C ζ) (pureOp a) = 0 ∧
      marginalAgreement 2 (phaseMemory C ζ) (pureOp a) := by
  obtain ⟨a, b, e, hp⟩ := exists_pattern_of_carries hR h
  obtain ⟨θ, t, hθ, ht, hloc⟩ := local_of_solves hp.solves hζ
  obtain ⟨x₀, hx₀, hhid⟩ := exists_hidden (C := C) (k := 2) (by rw [hp.dualOrder_eq]; norm_num)
  refine ⟨fun x => localPhase t x * movedAmp C x₀ x, ?_, ?_, ?_⟩
  · rw [← twist_pure]
    exact density_twist ht (density_moved C x₀)
  · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hx : x ∈ C
    · have h1 : movedAmp C x₀ x = 0 :=
        amp_off _ fun h2 => hx₀ ((C.add_mem_iff_right hx).mp h2)
      simp only [pureOp, h1, mul_zero, star_zero]
    · simp only [phaseMemory, amp_off ζ hx, zero_mul]
  · rw [← twist_pure, phaseMemory_local C hθ hloc]
    exact agreement_twist ht (moved_agreement hhid)

/-! ### Recovery -/

theorem marginal_entry {C : Code ι} {ζ : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {g : Word ι}
    (hg : g ∈ C) (hm : Meets C g) {c : Word ι} (hc : c ∈ C) :
    2 ^ Module.finrank (ZMod 2) C * star (marginal (diffSites g 0) (phaseMemory C ζ)
      (restrictWord (diffSites g 0) c) (restrictWord (diffSites g 0) (c + g))) =
      ζ (c + g) * star (ζ c) := by
  classical
  have h1 : marginal (diffSites g 0) (phaseMemory C ζ)
      (restrictWord (diffSites g 0) c) (restrictWord (diffSites g 0) (c + g)) =
      phaseMemory C ζ c (c + g) := by
    unfold marginal
    rw [Finset.sum_eq_single c, Finset.sum_eq_single (c + g)]
    · refine if_pos ⟨rfl, rfl, fun i hi => ?_⟩
      rw [Pi.add_apply, off_supp i hi, add_zero]
    · intro y _ hy
      refine if_neg fun h => hy (eq_of_restrict (A := diffSites g 0) (fun i hi => ?_) h.2.1)
      rw [← h.2.2 i hi, Pi.add_apply, off_supp i hi, add_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases h : restrictWord (diffSites g 0) x = restrictWord (diffSites g 0) c ∧
          restrictWord (diffSites g 0) y = restrictWord (diffSites g 0) (c + g) ∧
          outsideEq (diffSites g 0) x y
      · rw [if_pos h]
        have hxC : x ∉ C := fun hxC => hx (injOn_of_meets hm hxC hc h.1)
        unfold phaseMemory
        rw [amp_off ζ hxC, zero_mul]
      · exact if_neg h
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : phaseAmplitude C ζ (c + g) = phaseAmplitude C ζ c * (ζ (c + g) * star (ζ c)) := by
    rw [← amp_shift hζ hg hm, shiftPhase_code hm hc, mul_comm]
  have h3 := amp_sq hζ c
  rw [uniformLaw_mem hc] at h3
  have h4 : (2 : ℂ) ^ Module.finrank (ZMod 2) C ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [h1]
  unfold phaseMemory
  rw [star_mul', star_star, h2]
  push_cast at h3
  have h5 : (2 : ℂ) ^ Module.finrank (ZMod 2) C *
      ((2 : ℂ) ^ Module.finrank (ZMod 2) C)⁻¹ = 1 := mul_inv_cancel₀ h4
  linear_combination ((2 : ℂ) ^ Module.finrank (ZMod 2) C * (ζ (c + g) * star (ζ c))) * h3 +
    (ζ (c + g) * star (ζ c)) * h5

theorem recover {C : Code ι} {ζ ζ' : Word ι → ℂ} (hζ : ∀ c ∈ C, ‖ζ c‖ = 1)
    (hζ' : ∀ c ∈ C, ‖ζ' c‖ = 1) {m r : ℕ} (P : ParentData C m r)
    (h : ∀ i, marginal (diffSites (P.g i) 0) (phaseMemory C ζ) =
      marginal (diffSites (P.g i) 0) (phaseMemory C ζ')) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ c ∈ C, ζ' c = θ * ζ c := by
  let ρ : Word ι → ℂ := fun c => ζ' c * star (ζ c)
  let K : Code ι :=
    { carrier := {g | g ∈ C ∧ ∀ c ∈ C, ρ (c + g) = ρ c}
      zero_mem' := ⟨C.zero_mem, fun c _ => by rw [add_zero]⟩
      add_mem' := fun {a b} ha hb => ⟨C.add_mem ha.1 hb.1, fun c hc => by
        rw [← add_assoc, hb.2 _ (C.add_mem hc ha.1), ha.2 c hc]⟩
      smul_mem' := fun t a ha => by
        rcases z2_cases t with ht | ht
        · rw [ht, zero_smul]
          exact ⟨C.zero_mem, fun c _ => by rw [add_zero]⟩
        · rw [ht, one_smul]
          exact ha }
  have hK : C ≤ K := by
    conv_lhs => rw [← P.g_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨(P.g_low i).1, fun c hc => ?_⟩
    have h1 := marginal_entry hζ (P.g_low i).1 (P.g_low i).2.2 hc
    have h2 := marginal_entry hζ' (P.g_low i).1 (P.g_low i).2.2 hc
    rw [← h i, h1] at h2
    have h3 := mul_star_of_norm (hζ _ (C.add_mem hc (P.g_low i).1))
    have h4 := mul_star_of_norm' (hζ' c hc)
    show ζ' (c + P.g i) * star (ζ (c + P.g i)) = ζ' c * star (ζ c)
    linear_combination (-(ζ' c * star (ζ (c + P.g i)))) * h2 + (ζ' c * star (ζ c)) * h3 -
      (ζ' (c + P.g i) * star (ζ (c + P.g i))) * h4
  refine ⟨ρ 0, ?_, fun c hc => ?_⟩
  · show ‖ζ' 0 * star (ζ 0)‖ = 1
    rw [norm_mul, norm_star, hζ 0 C.zero_mem, hζ' 0 C.zero_mem, one_mul]
  · have h1 := (hK hc).2 0 C.zero_mem
    rw [zero_add] at h1
    rw [← h1]
    show ζ' c = ζ' c * star (ζ c) * ζ c
    linear_combination (-(ζ' c)) * mul_star_of_norm' (hζ c hc)

end Stable

theorem stable : claimStable := by
  intro ι _ _ C _ hR k hk ζ hζ N hN
  exact ⟨stable_fidelity hR hk hζ hN, stable_distance hR hk hζ hN⟩

theorem agreement_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {M N : Op ι}
    (h : marginalAgreement k M N) : marginalAgreement k N M := fun A hA => (h A hA).symm

theorem threshold : claimThreshold := by
  intro ι _ _ C hC hR ζ hζ
  refine ⟨fun k hk => ?_, fun k h1 h2 N hN => ⟨localDist_le hN (density_phaseMemory C ζ hζ) k,
    stable_distance hR ?_ hζ hN⟩, fun h => ?_⟩
  · obtain ⟨ζ', hu, ho, ha⟩ := twin_orthogonal hζ hk
    exact ⟨ζ', hu, ho, ha,
      localDist_zero (density_phaseMemory C ζ hζ) (agreement_symm ha)⟩
  · by_cases h : Carries322 C
    · obtain ⟨a, b, e, hp⟩ := exists_pattern_of_carries hR h
      rw [hp.dualOrder_eq, hp.spanWeight_eq]
      exact (by norm_num : max 3 2 ≤ 3).trans (h2 h)
    · exact (max_le (dual_le_of_not_carries hC hR h) le_rfl).trans (h1 h)
  · obtain ⟨a, hd, ho, ha⟩ := carries_competitor hR h hζ
    exact ⟨a, hd, ho, ha, localDist_zero (density_phaseMemory C ζ hζ) (agreement_symm ha)⟩

theorem recovery : claimRecovery := by
  intro ι _ _ C ζ hζ
  exact ⟨fun g hg hm c hc => (marginal_entry hζ hg hm hc).symm,
    fun m r P ζ' hζ' h => recover hζ hζ' P h⟩

end Nightfall.GeometryOfStatistics
