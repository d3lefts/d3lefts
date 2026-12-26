import DRS6
import DRP5

/-! # Theorems 6.2 and 6.3 -/

open MeasureTheory Set Filter Topology

namespace Nightfall.Realization

/-! ### Theorem 6.2 -/

section Leak
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ħ T : ℝ}
  {Ham : ℝ → H →L[ℂ] H} {ψ : ℝ → H}

theorem comm_integ {P : H →L[ℂ] H} (h : IntervalIntegrable Ham volume 0 T) :
    IntervalIntegrable (fun s => ‖(Ham s).comp P - P.comp (Ham s)‖) volume 0 T := by
  let L : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    (ContinuousLinearMap.compL ℂ H H H).flip P - ContinuousLinearMap.compL ℂ H H H P
  have hL : ∀ A : H →L[ℂ] H, L A = A.comp P - P.comp A := fun A => rfl
  have h1 : IntervalIntegrable (fun s => L (Ham s)) volume 0 T :=
    ⟨L.integrable_comp h.1, L.integrable_comp h.2⟩
  simp only [hL] at h1
  exact h1.norm

/-- Vector form of the leakage bound. -/
theorem leak_vec (h : IsCoherent ħ T Ham ψ) {P : H →L[ℂ] H}
    (hs : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y)) (hi : ∀ x, P (P x) = P x)
    (h0 : P (ψ 0) = ψ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖ψ t - P (ψ t)‖ ≤ 1 / ħ * ∫ s in (0:ℝ)..t, ‖(Ham s).comp P - P.comp (Ham s)‖ := by
  let Q : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - P
  have hQ : ∀ x, Q x = x - P x := fun x => rfl
  have hQs : ∀ x y, inner ℂ (Q x) y = inner ℂ x (Q y) := by
    intro x y; rw [hQ, hQ, inner_sub_left, inner_sub_right, hs]
  have hQi : ∀ x, Q (Q x) = Q x := by
    intro x; simp only [hQ, map_sub, hi]; abel
  let K : ℝ → ℝ := fun s => ‖(Ham s).comp P - P.comp (Ham s)‖
  have hK : IntervalIntegrable K volume 0 T := comm_integ h.integ
  let y : ℝ → ℝ := fun s => (inner ℂ (ψ s) (Q (ψ s))).re
  have hy : ∀ s, y s = ‖Q (ψ s)‖ ^ 2 := by
    intro s
    show (inner ℂ (ψ s) (Q (ψ s))).re = _
    rw [← hQi (ψ s), ← hQs, inner_self_eq_norm_sq_to_K, hQi]; norm_cast
  have hyac : AbsolutelyContinuousOnInterval y 0 T := quad_ac h.ac Q
  have hbound : ∀ s ∈ Icc 0 T,
      |2 / ħ * (inner ℂ (ψ s) (Q (Ham s (ψ s)))).im| ≤ 2 / ħ * (‖Q (ψ s)‖ * K s) := by
    intro s hsT
    have e1 : inner ℂ (ψ s) (Q (Ham s (ψ s))) = inner ℂ (Q (ψ s)) (Ham s (Q (ψ s))) +
        inner ℂ (Q (ψ s)) (((Ham s).comp P - P.comp (Ham s)) (ψ s)) := by
      have a1 : inner ℂ (Q (ψ s)) (P (Ham s (ψ s))) = 0 := by
        have : P (Q (ψ s)) = 0 := by rw [hQ, map_sub, hi, sub_self]
        rw [← hs, this, inner_zero_left]
      rw [← hQs]
      show _ = _ + inner ℂ (Q (ψ s)) (Ham s (P (ψ s)) - P (Ham s (ψ s)))
      rw [inner_sub_right, a1, sub_zero, ← inner_add_right, ← map_add, hQ]
      congr 2; abel
    rw [e1, Complex.add_im, self_im (h.herm s), zero_add, abs_mul,
      abs_of_nonneg (div_nonneg zero_le_two h.hbar.le)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_two h.hbar.le)
    refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [h.norm_one hsT, mul_one]
  have hr : ∀ ε : ℝ, 0 < ε → ‖Q (ψ t)‖ ≤ ε + 1 / ħ * ∫ s in (0:ℝ)..t, K s := by
    intro ε hε
    let w : ℝ → ℝ := fun s => √(y s + ε ^ 2)
    have hyn : ∀ s, 0 ≤ y s := fun s => by rw [hy]; positivity
    have hpos : ∀ s, 0 < y s + ε ^ 2 := fun s => by have := hyn s; positivity
    have hwε : ∀ s, ε ≤ w s := fun s => Real.le_sqrt_of_sq_le (by have := hyn s; linarith)
    have hwac : AbsolutelyContinuousOnInterval w 0 T := by
      refine ac_of_dist_le (K := 1 / (2 * ε)) hyac fun a _ b _ => ?_
      rw [Real.dist_eq, Real.dist_eq]
      have e : (w a - w b) * (w a + w b) = y a - y b := by
        have h1 := Real.sq_sqrt (hpos a).le
        have h2 := Real.sq_sqrt (hpos b).le
        show (√(y a + ε ^ 2) - √(y b + ε ^ 2)) * (√(y a + ε ^ 2) + √(y b + ε ^ 2)) = _
        linear_combination h1 - h2
      have h3 : 2 * ε ≤ w a + w b := by linarith [hwε a, hwε b]
      rw [← e, abs_mul, abs_of_nonneg (show 0 ≤ w a + w b by linarith)]
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    let w' : ℝ → ℝ := fun s => (2 / ħ * (inner ℂ (ψ s) (Q (Ham s (ψ s)))).im) / (2 * w s)
    have hwd : ∀ᵐ s, s ∈ Ioo 0 T → HasDerivAt w (w' s) s := by
      filter_upwards [h.eq] with s hs' hsI
      have h1 := quad_deriv (h.herm s) hQs (hs' hsI)
      exact (h1.add_const (ε ^ 2)).sqrt (hpos s).ne'
    have hw := ac_integral h.time.le hwac hwd
    have hw1 := hw.2 0 t le_rfl ht.1 ht.2
    have hKt : IntervalIntegrable K volume 0 t := hK.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le h.time.le]; exact Icc_subset_Icc le_rfl ht.2)
    have hwt : IntervalIntegrable w' volume 0 t := hw.1.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le h.time.le]; exact Icc_subset_Icc le_rfl ht.2)
    have hle : ∫ s in (0:ℝ)..t, w' s ≤ ∫ s in (0:ℝ)..t, 1 / ħ * K s := by
      refine intervalIntegral.integral_mono_on ht.1 hwt (hKt.const_mul _) fun s hsI => ?_
      have hwp : 0 < w s := hε.trans_le (hwε s)
      have h1 := (le_abs_self _).trans (hbound s ⟨hsI.1, hsI.2.trans ht.2⟩)
      have h2 : ‖Q (ψ s)‖ ≤ w s := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [← hy]; have := sq_nonneg ε; linarith
      show (2 / ħ * (inner ℂ (ψ s) (Q (Ham s (ψ s)))).im) / (2 * w s) ≤ _
      rw [div_le_iff₀ (by linarith)]
      refine h1.trans ?_
      have h3 : ‖Q (ψ s)‖ * K s ≤ w s * K s := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg zero_le_two h.hbar.le)
      refine h4.trans (le_of_eq ?_)
      ring
    rw [hw1, intervalIntegral.integral_const_mul] at hle
    have hw0 : w 0 = ε := by
      have : y 0 = 0 := by rw [hy, hQ, h0, sub_self, norm_zero]; norm_num
      show √(y 0 + ε ^ 2) = ε
      rw [this, zero_add, Real.sqrt_sq hε.le]
    have h5 : ‖Q (ψ t)‖ ≤ w t := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← hy]; have := sq_nonneg ε; linarith
    rw [hw0] at hle
    linarith
  exact le_of_forall_pos_le_add fun ε hε => by rw [add_comm]; exact hr ε hε

end Leak

theorem proof_6_2 : claim_6_2 := by
  intro H _ _ _ ħ T Ham U P ρ₀ hħ hT hherm hint hU hUd hU0 hPs hPi hρ htr Q hQρ t ht
  haveI : CompleteSpace H := FiniteDimensional.complete ℂ H
  have hsym := hρ.isSymmetric
  let b := hsym.eigenvectorBasis rfl
  let lam : Fin (Module.finrank ℂ H) → ℝ := hsym.eigenvalues rfl
  have hb : ∀ i, ρ₀ (b i) = (lam i : ℂ) • b i := fun i => hsym.apply_eigenvectorBasis rfl i
  have hbn : ∀ i, inner ℂ (b i) (b i) = 1 := fun i => by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num
  have hlam : ∀ i, 0 ≤ lam i := by
    intro i
    have h1 := hρ.re_inner_nonneg_left (b i)
    rw [hb, inner_smul_left, hbn, mul_one] at h1
    simpa using h1
  have hsum : ∑ i, lam i = 1 := by
    rw [LinearMap.trace_eq_sum_inner ρ₀ b] at htr
    have : ∀ i, inner ℂ (b i) (ρ₀ (b i)) = (lam i : ℂ) := fun i => by
      rw [hb, inner_smul_right, hbn, mul_one]
    simp only [this] at htr
    exact_mod_cast htr
  have hQ : ∀ x, Q x = x - P x := fun x => rfl
  have hQs : ∀ x y, inner ℂ (Q x) y = inner ℂ x (Q y) := by
    intro x y; rw [hQ, hQ, inner_sub_left, inner_sub_right, hPs]
  have hQi : ∀ x, Q (Q x) = Q x := by
    intro x; simp only [hQ, map_sub, hPi]; abel
  -- eigenvectors of positive weight lie in the record subspace
  have hsupp : ∀ i, lam i ≠ 0 → P (b i) = b i := by
    intro i hi
    have h0 : Q (b i) = 0 := by
      have h1 : inner ℂ (Q (b i)) (ρ₀ (Q (b i))) = 0 := by
        rw [hQs, hQρ, inner_zero_right]
      have h2 : inner ℂ (Q (b i)) (ρ₀ (Q (b i))) =
          ∑ j, (lam j : ℂ) * (‖inner ℂ (b j) (Q (b i))‖ ^ 2 : ℝ) := by
        rw [← b.sum_inner_mul_inner]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hsym, hb, inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm (Q (b i)) (b j)]
        push_cast
        rw [← Complex.conj_mul']; ring
      rw [h2] at h1
      have h3 : ∑ j, lam j * ‖inner ℂ (b j) (Q (b i))‖ ^ 2 = 0 := by exact_mod_cast h1
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hlam j) (sq_nonneg _)).1 h3 i (Finset.mem_univ i)
      have h5 : inner ℂ (b i) (Q (b i)) = 0 := by
        rcases mul_eq_zero.1 h4 with h | h
        · exact absurd h hi
        · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
      rw [← hQi, ← hQs, inner_self_eq_zero] at h5
      exact h5
    rw [hQ, sub_eq_zero] at h0
    exact h0.symm
  have hcoh : ∀ i, IsCoherent ħ T Ham fun s => U s (b i) := by
    intro i
    refine ⟨hħ, hT, hherm, hint, ?_, ?_, ?_⟩
    · refine ac_of_dist_le (K := 1) hU fun x _ y _ => ?_
      rw [dist_eq_norm, dist_eq_norm, one_mul, ← ContinuousLinearMap.sub_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [b.orthonormal.1 i, mul_one]
    · filter_upwards [hUd] with s hs hsI
      let ev : (H →L[ℂ] H) →L[ℝ] H :=
        (ContinuousLinearMap.apply ℂ H (b i)).restrictScalars ℝ
      exact ev.hasFDerivAt.comp_hasDerivAt s (hs hsI)
    · show ‖U 0 (b i)‖ = 1
      rw [hU0]; exact b.orthonormal.1 i
  set J : ℝ := 1 / ħ * ∫ s in (0:ℝ)..t, ‖(Ham s).comp P - P.comp (Ham s)‖ with hJ
  have hJ0 : 0 ≤ J := mul_nonneg (div_nonneg zero_le_one hħ.le)
    (intervalIntegral.integral_nonneg ht.1 fun _ _ => norm_nonneg _)
  have hterm : ∀ i, lam i * ‖Q (U t (b i))‖ ^ 2 ≤ lam i * min 1 (J ^ 2) := by
    intro i
    by_cases hi : lam i = 0
    · rw [hi, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (hlam i)
    · have h1 : ‖Q (U t (b i))‖ ^ 2 = (inner ℂ (U t (b i)) (Q (U t (b i)))).re := by
        rw [← hQi (U t (b i)), ← hQs, inner_self_eq_norm_sq_to_K, hQi]; norm_cast
      have h2 : ‖Q (U t (b i))‖ ≤ 1 := by
        have h3 := (Complex.re_le_norm _).trans
          (norm_inner_le_norm (𝕜 := ℂ) (U t (b i)) (Q (U t (b i))))
        rw [← h1, (hcoh i).norm_one ht, one_mul] at h3
        by_contra hlt
        push_neg at hlt
        nlinarith
      exact pow_le_one₀ (norm_nonneg _) h2
    · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine leak_vec (hcoh i) hPs hPi ?_ ht
      show P (U 0 (b i)) = U 0 (b i)
      rw [hU0]; exact hsupp i hi
  have htrace : (LinearMap.trace ℂ H (Q.toLinearMap ∘ₗ (U t).toLinearMap ∘ₗ ρ₀ ∘ₗ
      (ContinuousLinearMap.adjoint (U t)).toLinearMap)).re = ∑ i, lam i * ‖Q (U t (b i))‖ ^ 2 := by
    have e1 : Q.toLinearMap ∘ₗ (U t).toLinearMap ∘ₗ ρ₀ ∘ₗ
        (ContinuousLinearMap.adjoint (U t)).toLinearMap =
        (Q.toLinearMap ∘ₗ (U t).toLinearMap ∘ₗ ρ₀) ∘ₗ
          (ContinuousLinearMap.adjoint (U t)).toLinearMap := rfl
    rw [e1, LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (inner ℂ (b i) (ContinuousLinearMap.adjoint (U t) (Q (U t (ρ₀ (b i)))))).re = _
    rw [ContinuousLinearMap.adjoint_inner_right, hb, map_smul, map_smul, inner_smul_right,
      ← hQi (U t (b i)), ← hQs, inner_self_eq_norm_sq_to_K, hQi]
    norm_cast
    exact (by rw [← Complex.ofReal_mul, Complex.ofReal_re] :
      (((lam i : ℝ) : ℂ) * ((‖Q (U t (b i))‖ ^ 2 : ℝ) : ℂ)).re = lam i * ‖Q (U t (b i))‖ ^ 2)
  rw [htrace]
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [← Finset.sum_mul, hsum, one_mul]

/-! ### Theorem 6.3 -/

section Exit
variable {𝒞 Ω : Type} [Fintype 𝒞] [DecidableEq 𝒞] [MeasurableSpace Ω] {T : ℝ}
  {q : 𝒞 → 𝒞 → ℝ → ℝ} {μ : Measure Ω} {X : ℝ → Ω → 𝒞} [IsProbabilityMeasure μ]

theorem flow_le (U : Finset 𝒞) (a : 𝒞 → 𝒞 → ℝ) (ha : ∀ c d, c ≠ d → 0 ≤ a c d) :
    ∑ c ∈ U, ∑ d ∈ Finset.univ.erase c, (a c d - a d c) ≤ ∑ c ∈ U, ∑ d ∈ Uᶜ, a c d := by
  have h : ∀ c, ∑ d ∈ Finset.univ.erase c, (a c d - a d c) =
      ∑ d ∈ U, (a c d - a d c) + ∑ d ∈ Uᶜ, (a c d - a d c) := fun c => by
    rw [Finset.sum_erase _ (sub_self _), Finset.sum_add_sum_compl]
  simp only [h, Finset.sum_add_distrib]
  have h0 : ∑ c ∈ U, ∑ d ∈ U, (a c d - a d c) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm, sub_self]
  rw [h0, zero_add]
  refine Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun d hd => ?_
  have hcd : d ≠ c := fun h => (Finset.mem_compl.1 hd) (h ▸ hc)
  linarith [ha d c hcd]

theorem JumpProcess.traffic_int (h : JumpProcess T q μ X) {c d : 𝒞} (hcd : c ≠ d) :
    IntegrableOn (fun r => q c d r * pm μ X univ d r) (Ioc 0 T) := by
  have h1 := (h.activity c d hcd).integral_prod_left
  refine h1.congr (Eventually.of_forall fun r => ?_)
  show ∫ ω, q c d r * (if X r ω = d then (1 : ℝ) else 0) ∂μ = _
  rw [integral_const_mul, ind_eq (X r) d, integral_indicator (h.meas r d), setIntegral_const,
    smul_eq_mul, mul_one]
  show _ = q c d r * pm μ X univ d r
  rw [pm_univ]

/-- The traffic out of `S`. -/
noncomputable def cross (q : 𝒞 → 𝒞 → ℝ → ℝ) (μ : Measure Ω) (X : ℝ → Ω → 𝒞) (S : Finset 𝒞)
    (r : ℝ) : ℝ := ∑ c ∈ Sᶜ, ∑ d ∈ S, q c d r * pm μ X univ d r

theorem JumpProcess.cross_int (h : JumpProcess T q μ X) (S : Finset 𝒞) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) : IntervalIntegrable (cross q μ X S) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  have : IntegrableOn (cross q μ X S) (Ioc 0 T) := by
    unfold cross
    refine (int_fsum _ fun c hc => (int_fsum _ fun d hd => ?_).1).1
    exact h.traffic_int fun e => (Finset.mem_compl.1 hc) (e ▸ hd)
  exact this.mono_set (Ioc_subset_Ioc hs ht)

/-- One step: leaving `S` between two times costs at most the traffic. -/
theorem JumpProcess.step_out (h : JumpProcess T q μ X)
    (hq : ∀ c d, c ≠ d → ∀ t ∈ Icc 0 T, 0 ≤ q c d t) (S : Finset 𝒞) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) {G : Set Ω} (hG : MeasurableSet[past X s] G)
    (hGS : ∀ ω ∈ G, X s ω ∈ S) :
    μ.real (G ∩ {ω | X t ω ∉ S}) ≤ ∫ r in s..t, cross q μ X S r := by
  have hG' := h.past_le s _ hG
  have h1 := h.sum_pm hG' t {c | c ∉ S}
  have e : Finset.univ.filter (· ∈ {c | c ∉ S}) = Sᶜ := by ext c; simp
  rw [e] at h1
  have h2 : μ.real (G ∩ {ω | X t ω ∉ S}) = ∑ c ∈ Sᶜ, pm μ X G c t := h1
  have hm := fun c => h.master hs hst ht hG c
  have h3 : ∀ c ∈ Sᶜ, pm μ X G c t = ∫ r in s..t, inflow q (pm μ X G) c r := by
    intro c hc
    have : pm μ X G c s = 0 := by
      have e : G ∩ {ω | X s ω = c} = ∅ := by
        ext ω
        constructor
        · rintro ⟨a, b⟩
          exact absurd (by have := hGS ω a; rwa [show X s ω = c from b] at this)
            (Finset.mem_compl.1 hc)
        · intro h; exact h.elim
      rw [pm, e]; simp
    rw [(hm c).2, this, sub_zero]
  rw [h2, Finset.sum_congr rfl h3]
  have hsum : IntervalIntegrable (fun r => ∑ c ∈ Sᶜ, inflow q (pm μ X G) c r) volume s t ∧
      ∫ r in s..t, ∑ c ∈ Sᶜ, inflow q (pm μ X G) c r =
        ∑ c ∈ Sᶜ, ∫ r in s..t, inflow q (pm μ X G) c r := by
    simp only [intervalIntegral.integral_of_le hst, intervalIntegrable_iff_integrableOn_Ioc_of_le
      hst]
    exact int_fsum _ fun c _ => (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 (hm c).1
  rw [← hsum.2]
  refine intervalIntegral.integral_mono_on hst hsum.1 (h.cross_int S hs hst ht) fun r hr => ?_
  have hr' : r ∈ Icc 0 T := ⟨hs.trans hr.1, hr.2.trans ht⟩
  have h4 := flow_le Sᶜ (fun c d => q c d r * pm μ X G d r) fun c d hcd =>
    mul_nonneg (hq c d hcd r hr') (pm_nonneg _ _ _)
  refine h4.trans ?_
  rw [compl_compl]
  refine Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun d hd => ?_
  have hcd : c ≠ d := fun e => (Finset.mem_compl.1 hc) (e ▸ hd)
  refine mul_le_mul_of_nonneg_left ?_ (hq c d hcd r hr')
  exact measureReal_mono (inter_subset_inter_left _ (subset_univ _))

/-- Leaving `S` on a finite grid. -/
theorem JumpProcess.grid_out (h : JumpProcess T q μ X)
    (hq : ∀ c d, c ≠ d → ∀ t ∈ Icc 0 T, 0 ≤ q c d t) (S : Finset 𝒞) (τ : ℕ → ℝ) (h0 : τ 0 = 0)
    (hmono : Monotone τ) : ∀ N, τ N ≤ T →
      μ.real ({ω | X 0 ω ∈ S} ∩ {ω | ∃ k ≤ N, X (τ k) ω ∉ S}) ≤ ∫ r in (0:ℝ)..τ N, cross q μ X S r
  | 0, _ => by
    have : {ω | X 0 ω ∈ S} ∩ {ω | ∃ k ≤ 0, X (τ k) ω ∉ S} = ∅ := by
      ext ω
      constructor
      · rintro ⟨a, k, hk, b⟩
        obtain rfl : k = 0 := Nat.le_zero.1 hk
        rw [h0] at b
        exact absurd a b
      · intro h; exact h.elim
    rw [this, h0]; simp
  | N + 1, hN => by
    have hle : τ N ≤ τ (N + 1) := hmono (Nat.le_succ N)
    have ih := h.grid_out hq S τ h0 hmono N (hle.trans hN)
    have hτ : ∀ k, 0 ≤ τ k := fun k => h0 ▸ hmono (Nat.zero_le k)
    let G : Set Ω := {ω | ∀ k ∈ Finset.range (N + 1), X (τ k) ω ∈ S}
    have hG : MeasurableSet[past X (τ N)] G := by
      have : G = ⋂ k ∈ Finset.range (N + 1), {ω | X (τ k) ω ∈ (S : Set 𝒞)} := by
        ext ω; simp [G]
      rw [this]
      exact Finset.measurableSet_biInter _ fun k hk =>
        past_mem ⟨hτ k, hmono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))⟩ _
    have h1 := h.step_out hq S (hτ N) hle hN hG fun ω hω => hω N (Finset.self_mem_range_succ N)
    have hsub : {ω | X 0 ω ∈ S} ∩ {ω | ∃ k ≤ N + 1, X (τ k) ω ∉ S} ⊆
        ({ω | X 0 ω ∈ S} ∩ {ω | ∃ k ≤ N, X (τ k) ω ∉ S}) ∪ (G ∩ {ω | X (τ (N + 1)) ω ∉ S}) := by
      rintro ω ⟨a, k, hk, b⟩
      by_cases hG : ω ∈ G
      · right
        refine ⟨hG, ?_⟩
        rcases Nat.lt_or_ge k (N + 1) with hlt | hge
        · exact absurd (hG k (Finset.mem_range.2 hlt)) b
        · obtain rfl : k = N + 1 := le_antisymm hk hge
          exact b
      · left
        refine ⟨a, ?_⟩
        have : ¬ ∀ k ∈ Finset.range (N + 1), X (τ k) ω ∈ S := hG
        push_neg at this
        obtain ⟨j, hj, hj'⟩ := this
        exact ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), hj'⟩
    have h2 := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (h.cross_int S le_rfl (hτ N) (hle.trans hN)) (h.cross_int S (hτ N) hle hN)]
    linarith

/-- First exit from `S`, over the whole continuous time interval. -/
theorem JumpProcess.exit_le (h : JumpProcess T q μ X)
    (hq : ∀ c d, c ≠ d → ∀ t ∈ Icc 0 T, 0 ≤ q c d t) (S : Finset 𝒞) {t : ℝ} (ht : t ∈ Icc 0 T) :
    μ.real ({ω | X 0 ω ∈ S} ∩ {ω | ∃ s ∈ Icc 0 t, X s ω ∉ S}) ≤
      ∫ r in (0:ℝ)..t, cross q μ X S r := by
  let τ : ℕ → ℕ → ℝ := fun n k => min ((k : ℝ) * (t / 2 ^ n)) t
  have hstep : ∀ n : ℕ, 0 ≤ t / 2 ^ n := fun n => div_nonneg ht.1 (by positivity)
  have hmono : ∀ n, Monotone (τ n) := fun n a b hab => min_le_min_right _
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) (hstep n))
  have h0 : ∀ n, τ n 0 = 0 := fun n => by simp [τ, ht.1]
  have hlast : ∀ n, τ n (2 ^ n) = t := fun n => by
    have : ((2 ^ n : ℕ) : ℝ) * (t / 2 ^ n) = t := by push_cast; field_simp
    simp only [τ, this, min_self]
  let E : ℕ → Set Ω := fun n => {ω | X 0 ω ∈ S} ∩ {ω | ∃ k ≤ 2 ^ n, X (τ n k) ω ∉ S}
  have hEmono : Monotone E := by
    refine monotone_nat_of_le_succ fun n => ?_
    rintro ω ⟨a, k, hk, b⟩
    refine ⟨a, 2 * k, ?_, ?_⟩
    · rw [pow_succ]; omega
    · have : τ (n + 1) (2 * k) = τ n k := by
        simp only [τ]; congr 1; push_cast; rw [pow_succ]; field_simp
      rw [this]; exact b
  have hsub : {ω | X 0 ω ∈ S} ∩ {ω | ∃ s ∈ Icc 0 t, X s ω ∉ S} ⊆ ⋃ n, E n := by
    rintro ω ⟨a, s, hs, b⟩
    rcases hs.2.eq_or_lt with rfl | hlt
    · refine mem_iUnion.2 ⟨0, a, 1, by simp, ?_⟩
      have := hlast 0
      simp only [pow_zero] at this
      rw [this]; exact b
    · have hr := h.rcont ω s ⟨hs.1, hlt.trans_le ht.2⟩
      obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show s < t from hlt)).1 hr
      have hu0 : s < u := hu
      have ht0 : 0 < t := hs.1.trans_lt hlt
      -- a grid fine enough
      obtain ⟨n, hn⟩ : ∃ n : ℕ, t / 2 ^ n < u - s := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / (u - s)) (one_lt_two : (1:ℝ) < 2)
        refine ⟨n, ?_⟩
        rw [div_lt_iff₀ (sub_pos.2 hu0)] at hn
        rw [div_lt_iff₀ (by positivity)]
        linarith
      have hp : 0 < t / 2 ^ n := by positivity
      let k : ℕ := ⌊s / (t / 2 ^ n)⌋₊ + 1
      have hk1 : s < (k : ℝ) * (t / 2 ^ n) := by
        have := Nat.lt_floor_add_one (s / (t / 2 ^ n))
        rw [div_lt_iff₀ hp] at this
        simpa [k] using this
      have hk2 : (k : ℝ) * (t / 2 ^ n) ≤ s + t / 2 ^ n := by
        have := Nat.floor_le (div_nonneg hs.1 hp.le)
        rw [le_div_iff₀ hp] at this
        simp only [k]; push_cast; linarith
      have hk3 : k ≤ 2 ^ n := by
        have h1 : s / (t / 2 ^ n) < ((2 ^ n : ℕ) : ℝ) := by
          rw [div_lt_iff₀ hp]; push_cast
          have : (2:ℝ) ^ n * (t / 2 ^ n) = t := by field_simp
          rw [this]; exact hlt
        exact Nat.succ_le_of_lt ((Nat.floor_lt (div_nonneg hs.1 hp.le)).2 h1)
      have hk4 : (k : ℝ) * (t / 2 ^ n) ≤ t := by
        have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hk3) hp.le
        refine this.trans (le_of_eq ?_)
        push_cast; field_simp
      refine mem_iUnion.2 ⟨n, a, k, hk3, ?_⟩
      have : τ n k = (k : ℝ) * (t / 2 ^ n) := min_eq_left hk4
      rw [this]
      have hX : X ((k : ℝ) * (t / 2 ^ n)) ω = X s ω := hu' ⟨hk1, by linarith⟩
      rw [hX]; exact b
  set I : ℝ := ∫ r in (0:ℝ)..t, cross q μ X S r with hI
  have hEn : ∀ n, μ (E n) ≤ ENNReal.ofReal I := by
    intro n
    have h1 := h.grid_out hq S (τ n) (h0 n) (hmono n) (2 ^ n) (by rw [hlast]; exact ht.2)
    rw [hlast] at h1
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h1
  have hI0 : 0 ≤ I := by
    have h1 := h.grid_out hq S (τ 0) (h0 0) (hmono 0) (2 ^ 0) (by rw [hlast]; exact ht.2)
    rw [hlast] at h1
    exact measureReal_nonneg.trans h1
  have h1 : μ ({ω | X 0 ω ∈ S} ∩ {ω | ∃ s ∈ Icc 0 t, X s ω ∉ S}) ≤ ENNReal.ofReal I :=
    (measure_mono hsub).trans (le_of_tendsto' (tendsto_measure_iUnion_atTop hEmono) hEn)
  exact ENNReal.toReal_le_of_le_ofReal hI0 h1

end Exit

theorem Model.q_nonneg {𝒞 H Ω : Type} [Fintype 𝒞] [DecidableEq 𝒞] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace Ω] (M : Model 𝒞 H Ω) (c d : 𝒞) :
    ∀ t ∈ Icc 0 M.T, 0 ≤ M.q c d t := by
  intro t ht
  unfold Model.q rateOf
  split_ifs with h
  · exact div_nonneg ((M.traffic t ht).1 c d) h.le
  · exact le_rfl

theorem Model.cross_eq {𝒞 H Ω : Type} [Fintype 𝒞] [DecidableEq 𝒞] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [MeasurableSpace Ω] (M : Model 𝒞 H Ω)
    (S : Finset 𝒞) {r : ℝ} (hr : r ∈ Icc 0 M.T) :
    cross M.q M.μ M.X S r = ∑ c ∈ Sᶜ, ∑ d ∈ S, M.F c d r := by
  refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d hd => ?_
  have hcd : c ≠ d := fun e => (Finset.mem_compl.1 hc) (e ▸ hd)
  haveI := M.prob
  rw [pm_univ, M.born hr, M.rate_mul hr hcd]

/-- No traffic between labels with vanishing Hamiltonian block and no symmetric residual. -/
theorem Model.no_cross {𝒞 H Ω : Type} [Fintype 𝒞] [DecidableEq 𝒞] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace Ω] (M : Model 𝒞 H Ω) {r : ℝ} (hr : r ∈ Icc 0 M.T)
    {c d : 𝒞} (hcd : c ≠ d) (h : ∀ x, M.R.P c (M.Ham r (M.R.P d x)) = 0)
    (hS : min (M.F c d r) (M.F d c r) = 0) : M.F c d r = 0 := by
  have h1 : M.F c d r - M.F d c r = curr M.ħ M.R (M.Ham r) (M.ψ r) c d :=
    (M.traffic r hr).2.2.1 c d hcd
  have h2 : curr M.ħ M.R (M.Ham r) (M.ψ r) c d = 0 := by
    unfold curr; rw [h]; simp
  rw [h2] at h1
  have h3 : M.F d c r = M.F c d r := by linarith
  rwa [h3, min_self] at hS

theorem proof_6_3 : claim_6_3 := by
  intro 𝒞 H Ω _ _ _ _ _ _ M S h0 t ht
  haveI := M.prob
  have hX0 : M.μ {ω | M.X 0 ω ∉ S} = 0 := by
    have h1 := M.jump.sum_pm MeasurableSet.univ 0 {c | c ∉ S}
    rw [univ_inter] at h1
    have h2 : M.μ.real {ω | M.X 0 ω ∉ S} = 0 := by
      refine h1.trans (Finset.sum_eq_zero fun c hc => ?_)
      rw [pm_univ, M.init]
      exact h0 c (by simpa using hc)
    exact (measureReal_eq_zero_iff).1 h2
  have hae : M.μ.real {ω | ∃ s ∈ Icc 0 t, M.X s ω ∉ S} =
      M.μ.real ({ω | M.X 0 ω ∈ S} ∩ {ω | ∃ s ∈ Icc 0 t, M.X s ω ∉ S}) := by
    refine measureReal_congr ?_
    have h3 : ∀ᵐ ω ∂M.μ, M.X 0 ω ∈ S := by
      rw [ae_iff]; exact hX0
    filter_upwards [h3] with ω hω
    refine propext ⟨fun h => ⟨hω, h⟩, fun h => h.2⟩
  have hI : ∫ r in (0:ℝ)..t, cross M.q M.μ M.X S r =
      ∫ s in (0:ℝ)..t, ∑ c ∈ Sᶜ, ∑ d ∈ S, M.F c d s := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht.1] at hr
    exact M.cross_eq S ⟨hr.1, hr.2.trans ht.2⟩
  have hmain : M.μ.real {ω | ∃ s ∈ Icc 0 t, M.X s ω ∉ S} ≤
      ∫ s in (0:ℝ)..t, ∑ c ∈ Sᶜ, ∑ d ∈ S, M.F c d s := by
    rw [hae, ← hI]
    exact M.jump.exit_le (fun c d _ => M.q_nonneg c d) S ht
  refine ⟨le_min measureReal_le_one hmain, ?_⟩
  intro 𝓗 Rec lab horth hl hr hcomm hres hlab
  have hF : ∀ s ∈ Icc 0 M.T, ∀ c ∉ S, ∀ d ∈ S, M.F c d s = 0 := by
    intro s hs c hc d hd
    refine M.no_cross hs (fun e => hc (e ▸ hd)) (fun x => ?_) (hres s hs c d (hlab c hc d hd))
    rw [← hl d x, hcomm s hs, ← hr c, horth _ _ (hlab c hc d hd), map_zero]
  refine ⟨hF, le_antisymm (hmain.trans (le_of_eq ?_)) measureReal_nonneg⟩
  have : ∫ s in (0:ℝ)..t, ∑ c ∈ Sᶜ, ∑ d ∈ S, M.F c d s = ∫ _s in (0:ℝ)..t, (0:ℝ) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht.1] at hr
    exact Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun d hd =>
      hF r ⟨hr.1, hr.2.trans ht.2⟩ c (Finset.mem_compl.1 hc) d hd
  rw [this]; simp

end Nightfall.Realization
