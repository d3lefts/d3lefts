import DRCoh
import DRFwd

/-! # Proposition 5.5 -/

open MeasureTheory Set Filter Topology

namespace Nightfall.Realization

section Labels
variable {𝒞 Ω : Type} [Fintype 𝒞] [DecidableEq 𝒞] [MeasurableSpace Ω] {T : ℝ}
  {q : 𝒞 → 𝒞 → ℝ → ℝ} {μ : Measure Ω} {X : ℝ → Ω → 𝒞} [IsProbabilityMeasure μ]

theorem label_expand (φ : 𝒞 → ℝ) (x : 𝒞) : φ x = ∑ d, φ d * if x = d then 1 else 0 := by
  simp

theorem JumpProcess.label_int (h : JumpProcess T q μ X) (t : ℝ) (d : 𝒞) :
    Integrable (fun ω => if X t ω = d then (1 : ℝ) else 0) μ := by
  rw [ind_eq (X t) d]
  exact (integrable_const (1 : ℝ)).indicator (h.meas t d)

theorem JumpProcess.setInt_label (h : JumpProcess T q μ X) (φ : 𝒞 → ℝ) (t : ℝ) (A : Set Ω) :
    ∫ ω in A, φ (X t ω) ∂μ = ∑ d, φ d * pm μ X A d t := by
  have e : (fun ω => φ (X t ω)) = fun ω => ∑ d, φ d * if X t ω = d then (1 : ℝ) else 0 :=
    funext fun ω => label_expand φ _
  rw [e, (int_fsum _ fun d _ => ((h.label_int t d).const_mul (φ d)).integrableOn).2]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_const_mul]
  congr 1
  rw [ind_eq (X t) d, integral_indicator (h.meas t d), setIntegral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply (h.meas t d), pm, inter_comm]

theorem JumpProcess.future_meas (h : JumpProcess T q μ X) (I : Finset ℝ) (B : ℝ → Set 𝒞) :
    MeasurableSet {ω | ∀ r ∈ I, X r ω ∈ B r} := by
  have : {ω | ∀ r ∈ I, X r ω ∈ B r} = ⋂ r ∈ I, {ω | X r ω ∈ B r} := by ext; simp
  rw [this]
  exact I.measurableSet_biInter fun r _ => h.measSet r _

/-- Conditioning on the whole realized past is conditioning on the present label. -/
theorem JumpProcess.condExp_markov (h : JumpProcess T q μ X) (hT : 0 ≤ T)
    (hu : ForwardUnique T q fun c => μ.real {ω | X 0 ω = c}) {t : ℝ} (ht : t ∈ Icc 0 T)
    (I : Finset ℝ) (B : ℝ → Set 𝒞) (hI : ∀ r ∈ I, r ∈ Icc t T) :
    μ[{ω | ∀ r ∈ I, X r ω ∈ B r}.indicator (fun _ => (1 : ℝ)) | past X t] =ᵐ[μ] fun ω =>
      μ.real ({ω | ∀ r ∈ I, X r ω ∈ B r} ∩ {ω' | X t ω' = X t ω}) /
        μ.real {ω' | X t ω' = X t ω} := by
  set E : Set Ω := {ω | ∀ r ∈ I, X r ω ∈ B r} with hE
  have hEm : MeasurableSet E := h.future_meas I B
  let φ : 𝒞 → ℝ := fun d => μ.real (E ∩ {ω' | X t ω' = d}) / μ.real {ω' | X t ω' = d}
  have hφ : Integrable (fun ω => φ (X t ω)) μ := by
    have e : (fun ω => φ (X t ω)) = fun ω => ∑ d, φ d * if X t ω = d then (1 : ℝ) else 0 :=
      funext fun ω => label_expand φ _
    rw [e]
    exact (int_fsum _ fun d _ => (h.label_int t d).const_mul (φ d)).1
  have hφm : Measurable[past X t] fun ω => φ (X t ω) := by
    intro S _
    exact past_mem (X := X) (s := t) (r := t) ⟨ht.1, le_rfl⟩ (φ ⁻¹' S)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (h.past_le t)
    ((integrable_const (1 : ℝ)).indicator hEm) (fun _ _ _ => hφ.integrableOn) ?_
    hφm.stronglyMeasurable.aestronglyMeasurable).symm
  intro A hA _
  have hA' : MeasurableSet A := h.past_le t _ hA
  show ∫ ω in A, φ (X t ω) ∂μ = _
  rw [h.setInt_label φ t A, integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply hEm, inter_comm, ← h.sum_pm_univ (hA'.inter hEm) t]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hM := h.markov hT hu ht hA d B I hI
  have e1 : pm μ X (A ∩ E) d t = μ.real (A ∩ {ω | X t ω = d} ∩ E) := by
    rw [pm, inter_right_comm]
  rcases eq_or_ne (μ.real {ω | X t ω = d}) 0 with h0 | h0
  · have z1 : pm μ X A d t = 0 :=
      le_antisymm (h0 ▸ measureReal_mono inter_subset_right) measureReal_nonneg
    have z2 : pm μ X (A ∩ E) d t = 0 :=
      le_antisymm (h0 ▸ measureReal_mono inter_subset_right) measureReal_nonneg
    rw [z1, z2, mul_zero]
  · rw [e1]
    show μ.real (E ∩ {ω | X t ω = d}) / μ.real {ω | X t ω = d} * μ.real (A ∩ {ω | X t ω = d}) = _
    rw [div_mul_eq_mul_div, div_eq_iff h0, hM, inter_comm E, mul_comm]

/-- Right derivatives of the restricted weights for continuous rates. -/
theorem JumpProcess.pm_deriv (h : JumpProcess T q μ X) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (hq : ∀ c d, c ≠ d → ContinuousOn (q c d) (Icc s T)) {A : Set Ω}
    (hA : MeasurableSet[past X s] A) (c : 𝒞) {t : ℝ} (ht : t ∈ Icc s T) :
    HasDerivWithinAt (pm μ X A c) (inflow q (pm μ X A) c t) (Icc s T) t := by
  have hm := fun c t (ht : t ∈ Icc s T) => h.master hs ht.1 ht.2 hA c
  have hc : ∀ c, ContinuousOn (pm μ X A c) (Icc s T) := by
    intro c
    have h1 := intervalIntegral.continuousOn_primitive_interval' (hm c T ⟨hsT, le_rfl⟩).1
      left_mem_uIcc
    rw [uIcc_of_le hsT] at h1
    refine (h1.const_add (pm μ X A c s)).congr fun x hx => ?_
    show pm μ X A c x = pm μ X A c s + _
    rw [(hm c x hx).2]; ring
  refine hasDerivWithin_of_integral hsT ?_ (fun x hx => ?_) ht
  · unfold inflow
    refine contOn_fsum _ fun d hd => ?_
    have hd' : d ≠ c := Finset.ne_of_mem_erase hd
    exact ((hq c d hd'.symm).mul (hc d)).sub ((hq d c hd').mul (hc c))
  · rw [(hm c x hx).2]; ring

end Labels

theorem cyc_inflow (b : ℝ) (ν : Fin 3 → ℝ → ℝ) (t : ℝ) :
    inflow (cycRate b) ν 0 t = b * ν 2 t - b * ν 0 t ∧
    inflow (cycRate b) ν 1 t = b * ν 0 t - b * ν 1 t ∧
    inflow (cycRate b) ν 2 t = b * ν 1 t - b * ν 2 t := by
  have h : ∀ c, inflow (cycRate b) ν c t =
      ∑ d, if d = c then 0 else cycRate b c d t * ν d t - cycRate b d c t * ν c t := by
    intro c
    unfold inflow
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; simp
  refine ⟨?_, ?_, ?_⟩ <;> rw [h, Fin.sum_univ_three] <;> simp [cycRate] <;> ring

theorem cyc_not_markov {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T b : ℝ} {X : ℝ → Ω → Fin 3} (hT : 0 < T) (hb : 0 < b) (h : JumpProcess T (cycRate b) μ X)
    (hi : ∀ c, μ.real {ω | X 0 ω = c} = 1 / 3) :
    let Y : ℝ → Ω → Bool := fun t ω => decide (X t ω = 2)
    ¬ ∀ s t u, 0 ≤ s → s ≤ t → t ≤ u → u ≤ T → ∀ x y z,
      μ.real {ω | Y s ω = x ∧ Y t ω = y ∧ Y u ω = z} * μ.real {ω | Y t ω = y} =
        μ.real {ω | Y s ω = x ∧ Y t ω = y} * μ.real {ω | Y t ω = y ∧ Y u ω = z} := by
  intro Y hM
  have hc : ∀ s c d, c ≠ d → ContinuousOn (cycRate b c d) (Icc s T) := fun s c d _ => by
    unfold cycRate; exact continuousOn_const
  have hbd : ∀ c d, c ≠ d → ∀ t ∈ Icc 0 T, 0 ≤ cycRate b c d t ∧ cycRate b c d t ≤ b := by
    intro c d _ t _
    unfold cycRate; split_ifs
    · exact ⟨hb.le, le_rfl⟩
    · exact ⟨le_rfl, hb.le⟩
  -- the one-time law stays uniform
  have hunif : ∀ t ∈ Icc 0 T, ∀ c, pm μ X univ c t = 1 / 3 := by
    intro t ht c
    refine forward_unique_bdd hT.le hbd (fun _ => 1 / 3) (pm μ X univ) (fun _ _ => 1 / 3)
      (h.forward hT.le) ?_ (fun c => by rw [pm_univ, hi]) (fun _ => rfl) t ht c
    have hz : ∀ c t, inflow (cycRate b) (fun _ _ => (1 / 3 : ℝ)) c t = 0 := by
      intro c t
      obtain ⟨h0, h1, h2⟩ := cyc_inflow b (fun _ _ => (1 / 3 : ℝ)) t
      fin_cases c
      · exact h0.trans (by ring)
      · exact h1.trans (by ring)
      · exact h2.trans (by ring)
    refine forward_of_integral hT.le fun c => ?_
    have : inflow (cycRate b) (fun _ _ => (1 / 3 : ℝ)) c = fun _ => 0 := funext fun t => hz c t
    rw [this]
    exact ⟨intervalIntegrable_const, fun t _ => by simp⟩
  let A : Set Ω := {ω | X 0 ω = 2}
  have hA : MeasurableSet[past X 0] A := past_mem (X := X) (r := 0) ⟨le_rfl, le_rfl⟩ {2}
  -- the Markov property would equalize the two hidden cells
  have heq : ∀ t ∈ Ico 0 T, pm μ X A 1 t = pm μ X A 0 t := by
    intro t ht
    have htI : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    let C : Set Ω := {ω | X t ω ∈ ({2}ᶜ : Set (Fin 3))}
    have hC : MeasurableSet[past X t] C := past_mem (X := X) (r := t) ⟨ht.1, le_rfl⟩ _
    have hAC : MeasurableSet[past X t] (A ∩ C) := (past_mono ht.1 _ hA).inter hC
    have hsum : ∀ D : Set Ω, MeasurableSet D →
        μ.real (D ∩ C) = pm μ X D 0 t + pm μ X D 1 t := by
      intro D hD
      classical
      rw [h.sum_pm hD t]
      have : Finset.univ.filter (· ∈ ({2}ᶜ : Set (Fin 3))) = {0, 1} := by
        ext x; fin_cases x <;> simp
      rw [this, Finset.sum_pair (by decide)]
    have hA' : MeasurableSet A := h.past_le 0 _ hA
    have hCr : μ.real C = 2 / 3 := by
      have := hsum univ MeasurableSet.univ
      rw [univ_inter, hunif t htI, hunif t htI] at this
      rw [this]; norm_num
    have key : ∀ u ∈ Icc t T, pm μ X (A ∩ C) 2 u * (2 / 3) =
        (pm μ X A 0 t + pm μ X A 1 t) * pm μ X C 2 u := by
      intro u hu
      have := hM 0 t u le_rfl ht.1 hu.1 hu.2 true false true
      have e1 : {ω | Y 0 ω = true ∧ Y t ω = false ∧ Y u ω = true} =
          A ∩ C ∩ {ω | X u ω = 2} := by
        ext ω; simp [Y, A, C, and_assoc]
      have e2 : {ω | Y t ω = false} = C := by ext ω; simp [Y, C]
      have e3 : {ω | Y 0 ω = true ∧ Y t ω = false} = A ∩ C := by ext ω; simp [Y, A, C]
      have e4 : {ω | Y t ω = false ∧ Y u ω = true} = C ∩ {ω | X u ω = 2} := by
        ext ω; simp [Y, C]
      rw [e1, e2, e3, e4, hCr, hsum A hA'] at this
      exact this
    have d1 := (h.pm_deriv ht.1 ht.2.le (hc t) hAC 2 (t := t) ⟨le_rfl, ht.2.le⟩).mul_const (2 / 3)
    have d2 := (h.pm_deriv ht.1 ht.2.le (hc t) hC 2 (t := t) ⟨le_rfl, ht.2.le⟩).const_mul
      (pm μ X A 0 t + pm μ X A 1 t)
    have d3 := d1.congr (f₁ := fun u => (pm μ X A 0 t + pm μ X A 1 t) * pm μ X C 2 u)
      (fun u hu => (key u hu).symm) (key t ⟨le_rfl, ht.2.le⟩).symm
    have hd := (uniqueDiffOn_Icc ht.2 t ⟨le_rfl, ht.2.le⟩).eq_deriv _ d3 d2
    rw [(cyc_inflow b _ t).2.2, (cyc_inflow b _ t).2.2] at hd
    classical
    have p1 : ∀ D : Set Ω, pm μ X (D ∩ C) 1 t = pm μ X D 1 t := fun D => by
      rw [pm_inter, if_pos (by simp)]
    have p2 : ∀ D : Set Ω, pm μ X (D ∩ C) 2 t = 0 := fun D => by
      rw [pm_inter, if_neg (by simp)]
    have e5 : C = univ ∩ C := (univ_inter C).symm
    rw [p1, p2, e5, p1, p2, hunif t htI] at hd
    have hb' : b * (pm μ X A 1 t - pm μ X A 0 t) = 0 := by linarith
    rcases mul_eq_zero.1 hb' with h0 | h0
    · exact absurd h0 hb.ne'
    · linarith
  -- but they separate at rate `b/3` at time zero
  have h0T : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have a1 := h.pm_deriv le_rfl hT.le (hc 0) hA 1 h0T
  have a0 := h.pm_deriv le_rfl hT.le (hc 0) hA 0 h0T
  have hsub : Icc 0 (T / 2) ⊆ Icc 0 T := Icc_subset_Icc le_rfl (by linarith)
  have a2 := (a0.mono hsub).congr (f₁ := pm μ X A 1)
    (fun u hu => heq u ⟨hu.1, by have := hu.2; linarith⟩) (heq 0 ⟨le_rfl, hT⟩)
  have hd := (uniqueDiffOn_Icc (show (0:ℝ) < T / 2 by linarith) 0
    ⟨le_rfl, by linarith⟩).eq_deriv _ (a1.mono hsub) a2
  have v2 : pm μ X A 2 0 = 1 / 3 := by
    rw [pm]; show μ.real ({ω | X 0 ω = 2} ∩ {ω | X 0 ω = 2}) = _
    rw [inter_self, hi]
  have v : ∀ c, c ≠ 2 → pm μ X A c 0 = 0 := by
    intro c hc
    have : A ∩ {ω | X 0 ω = c} = ∅ := by
      ext ω
      constructor
      · rintro ⟨h1, h2⟩
        exact hc ((show X 0 ω = c from h2).symm.trans h1)
      · intro h; exact h.elim
    rw [pm, this]; simp
  rw [(cyc_inflow b _ 0).1, (cyc_inflow b _ 0).2.1, v2, v 0 (by decide), v 1 (by decide)] at hd
  linarith

theorem proof_5_5 : claim_5_5 := by
  refine ⟨?_, fun Ω _ μ _ T b X hT hb h hi => cyc_not_markov hT hb h hi⟩
  intro 𝒞 H Ω _ _ _ _ _ _ M t ht
  haveI := M.prob
  refine ⟨fun I B hI => M.jump.condExp_markov M.coh.time.le M.regular' ht I B hI, ?_⟩
  intro 𝒜 _ _ π a qA hq
  have hset : ∀ E : Set Ω, MeasurableSet E → M.μ.real (E ∩ {ω | π (M.X t ω) = a}) =
      ∑ d ∈ Finset.univ.filter fun d => π d = a, M.μ.real (E ∩ {ω | M.X t ω = d}) := by
    intro E hE
    have := M.jump.sum_pm hE t {d | π d = a}
    refine this.trans (Finset.sum_congr ?_ fun _ _ => rfl)
    ext d; simp
  have hb : ∀ d, M.μ.real {ω | M.X t ω = d} = bornW M.R (M.ψ t) d := M.born ht
  have hA : M.μ.real {ω | π (M.X t ω) = a} = qA := by
    have := hset univ MeasurableSet.univ
    simp only [univ_inter, hb] at this
    exact this
  refine ⟨hA, fun d => ?_, fun E hE => ?_⟩
  · rw [hA]
    split_ifs with hd
    · congr 1
      rw [← hb d]
      congr 1; ext ω
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [show M.X t ω = d from h]; exact hd⟩⟩
    · have : {ω | M.X t ω = d ∧ π (M.X t ω) = a} = ∅ := by
        ext ω
        constructor
        · rintro ⟨h1, h2⟩; exact hd (h1 ▸ h2)
        · intro h; exact h.elim
      rw [this]; simp
  · rw [hA, hset E hE, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hb d]
    rcases eq_or_ne (bornW M.R (M.ψ t) d) 0 with h0 | h0
    · have : M.μ.real (E ∩ {ω | M.X t ω = d}) = 0 :=
        le_antisymm ((measureReal_mono inter_subset_right).trans (by rw [hb d, h0]))
          measureReal_nonneg
      rw [this, h0]; simp
    · field_simp

end Nightfall.Realization
