import DRS13
import DRP5
import DRP8

/-! # Sections 8.3 and 8.4: proofs -/

open MeasureTheory Set Filter Topology

namespace Nightfall.Realization

theorem tend_fsum {ι α : Type} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

section Short
variable {𝒞 Ω : Type} [Fintype 𝒞] [DecidableEq 𝒞] [MeasurableSpace Ω] {T : ℝ}
  {q : 𝒞 → 𝒞 → ℝ → ℝ} {μ : Measure Ω} {X : ℝ → Ω → 𝒞} [IsProbabilityMeasure μ]

theorem JumpProcess.pm_cont (h : JumpProcess T q μ X) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    {A : Set Ω} (hA : MeasurableSet[past X s] A) (c : 𝒞) :
    ContinuousOn (pm μ X A c) (Icc s T) := by
  have hm := fun t (ht : t ∈ Icc s T) => h.master hs ht.1 ht.2 hA c
  have h1 := intervalIntegral.continuousOn_primitive_interval' (hm T ⟨hsT, le_rfl⟩).1
    left_mem_uIcc
  rw [uIcc_of_le hsT] at h1
  refine (h1.const_add (pm μ X A c s)).congr fun x hx => ?_
  show pm μ X A c x = pm μ X A c s + _
  rw [(hm x hx).2]; ring

/-- Short-time law under continuity of the rates at the initial time only. -/
theorem JumpProcess.pm_deriv0 (h : JumpProcess T q μ X) {s : ℝ} (hs : 0 ≤ s) (hsT : s < T)
    (hq : ∀ c d, c ≠ d → ContinuousWithinAt (q c d) (Icc s T) s) {A : Set Ω}
    (hA : MeasurableSet[past X s] A) (c : 𝒞) :
    HasDerivWithinAt (pm μ X A c) (inflow q (pm μ X A) c s) (Icc s T) s := by
  have hsI : s ∈ Icc s T := ⟨le_rfl, hsT.le⟩
  have hm := fun t (ht : t ∈ Icc s T) => h.master hs ht.1 ht.2 hA c
  have hc : ContinuousWithinAt (inflow q (pm μ X A) c) (Icc s T) s := by
    have : ∀ d ∈ Finset.univ.erase c, ContinuousWithinAt
        (fun r => q c d r * pm μ X A d r - q d c r * pm μ X A c r) (Icc s T) s := by
      intro d hd
      have hd' : d ≠ c := Finset.ne_of_mem_erase hd
      exact ((hq c d hd'.symm).mul (h.pm_cont hs hsT.le hA d s hsI)).sub
        ((hq d c hd').mul (h.pm_cont hs hsT.le hA c s hsI))
    exact tend_fsum _ this
  have hIoi : Icc s T ∈ 𝓝[>] s := mem_of_superset (Ioc_mem_nhdsGT hsT) Ioc_subset_Icc_self
  have hc' : ContinuousWithinAt (inflow q (pm μ X A) c) (Ioi s) s :=
    hc.mono_of_mem_nhdsWithin hIoi
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hsT.le).1 (hm T ⟨hsT.le, le_rfl⟩).1
  have h1 : HasDerivWithinAt (fun u => ∫ x in s..u, inflow q (pm μ X A) c x)
      (inflow q (pm μ X A) c s) (Ici s) s :=
    intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi s) IntervalIntegrable.refl
      ⟨Ioc s T, Ioc_mem_nhdsGT hsT, hi.aestronglyMeasurable⟩ hc'
  refine ((h1.mono Icc_subset_Ici_self).const_add (pm μ X A c s)).congr (fun x hx => ?_) ?_
  · rw [(hm x hx).2]; ring
  · simp

/-- Quadratic remainder for rates that are Lipschitz at the initial time. -/
theorem JumpProcess.pm_quad (h : JumpProcess T q μ X) {s L : ℝ} (hs : 0 ≤ s) (hsT : s < T)
    (hq : ∀ c d, c ≠ d → ∀ r ∈ Icc s T, |q c d r - q c d s| ≤ L * (r - s)) {A : Set Ω}
    (hA : MeasurableSet[past X s] A) (c : 𝒞) :
    ∃ K, ∀ δ, 0 ≤ δ → s + δ ≤ T →
      |pm μ X A c (s + δ) - pm μ X A c s - δ * inflow q (pm μ X A) c s| ≤ K * δ ^ 2 := by
  have hsub : 0 < T - s := sub_pos.2 hsT
  have hp0 : ∀ d r, 0 ≤ pm μ X A d r := fun d r => measureReal_nonneg
  have hp1 : ∀ d r, pm μ X A d r ≤ 1 := fun d r => measureReal_le_one
  -- a common bound for the rates
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ c d, c ≠ d → ∀ r ∈ Icc s T, |q c d r| ≤ B := by
    refine ⟨∑ c, ∑ d, |q c d s| + |L| * (T - s), by positivity, fun c d hcd r hr => ?_⟩
    have h1 := hq c d hcd r hr
    have h2 : |q c d s| ≤ ∑ c, ∑ d, |q c d s| :=
      (Finset.single_le_sum (f := fun d => |q c d s|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ d)).trans
      (Finset.single_le_sum (f := fun c => ∑ d, |q c d s|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ c))
    have h3 : L * (r - s) ≤ |L| * (T - s) := mul_le_mul (le_abs_self L) (by linarith [hr.2])
      (by linarith [hr.1]) (abs_nonneg _)
    have h4 : |q c d r| ≤ |q c d s| + |q c d r - q c d s| := by
      have := abs_add_le (q c d s) (q c d r - q c d s)
      rwa [add_sub_cancel] at this
    linarith
  set N : ℝ := Fintype.card 𝒞 with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hcard : ∀ c : 𝒞, ((Finset.univ.erase c).card : ℝ) ≤ N := fun c => by
    rw [hN, ← Finset.card_univ]; exact_mod_cast Finset.card_erase_le
  have hin : ∀ c, ∀ r ∈ Icc s T, |inflow q (pm μ X A) c r| ≤ N * (2 * B) := by
    intro c r hr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 * B) fun d hd => ?_).trans ?_
    · have hd' : d ≠ c := Finset.ne_of_mem_erase hd
      have a1 : |q c d r * pm μ X A d r| ≤ B := by
        rw [abs_mul, abs_of_nonneg (hp0 d r)]
        exact (mul_le_mul (hB c d hd'.symm r hr) (hp1 d r) (hp0 d r) hB0).trans (mul_one B).le
      have a2 : |q d c r * pm μ X A c r| ≤ B := by
        rw [abs_mul, abs_of_nonneg (hp0 c r)]
        exact (mul_le_mul (hB d c hd' r hr) (hp1 c r) (hp0 c r) hB0).trans (mul_one B).le
      have := abs_sub (q c d r * pm μ X A d r) (q d c r * pm μ X A c r)
      linarith
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard c) (by linarith)
  have hlip : ∀ c, ∀ r ∈ Icc s T, |pm μ X A c r - pm μ X A c s| ≤ N * (2 * B) * (r - s) := by
    intro c r hr
    rw [← (h.master hs hr.1 hr.2 hA c).2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := r)
      (f := inflow q (pm μ X A) c) (C := N * (2 * B)) fun x hx => by
        rw [uIoc_of_le hr.1] at hx
        exact hin c x ⟨hx.1.le, hx.2.trans hr.2⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hr.1)] at this
  set E : ℝ := |L| + B * (N * (2 * B)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hterm : ∀ c d, c ≠ d → ∀ e, ∀ r ∈ Icc s T,
      |q c d r * pm μ X A e r - q c d s * pm μ X A e s| ≤ E * (r - s) := by
    intro c d hcd e r hr
    have hr0 : 0 ≤ r - s := sub_nonneg.2 hr.1
    have e1 : q c d r * pm μ X A e r - q c d s * pm μ X A e s =
        (q c d r - q c d s) * pm μ X A e r + q c d s * (pm μ X A e r - pm μ X A e s) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hp0 e r)]
    have a1 : |q c d r - q c d s| * pm μ X A e r ≤ |L| * (r - s) := by
      refine (mul_le_mul (hq c d hcd r hr) (hp1 e r) (hp0 e r)
        ((abs_nonneg _).trans (hq c d hcd r hr))).trans ?_
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (le_abs_self L) hr0
    have a2 : |q c d s| * |pm μ X A e r - pm μ X A e s| ≤ B * (N * (2 * B) * (r - s)) :=
      mul_le_mul (hB c d hcd s ⟨le_rfl, hsT.le⟩) (hlip e r hr) (abs_nonneg _) hB0
    rw [hE]; linarith
  have hin2 : ∀ r ∈ Icc s T, |inflow q (pm μ X A) c r - inflow q (pm μ X A) c s| ≤
      N * (2 * E) * (r - s) := by
    intro r hr
    have hr0 : 0 ≤ r - s := sub_nonneg.2 hr.1
    unfold inflow
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 * E * (r - s)) fun d hd => ?_).trans ?_
    · have hd' : d ≠ c := Finset.ne_of_mem_erase hd
      have a1 := hterm c d hd'.symm d r hr
      have a2 := hterm d c hd' c r hr
      have e1 : q c d r * pm μ X A d r - q d c r * pm μ X A c r -
          (q c d s * pm μ X A d s - q d c s * pm μ X A c s) =
          (q c d r * pm μ X A d r - q c d s * pm μ X A d s) -
          (q d c r * pm μ X A c r - q d c s * pm μ X A c s) := by ring
      rw [e1]
      have := abs_sub (q c d r * pm μ X A d r - q c d s * pm μ X A d s)
        (q d c r * pm μ X A c r - q d c s * pm μ X A c s)
      linarith
    · rw [nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_right (hcard c) (by positivity : 0 ≤ 2 * E * (r - s))
      linarith
  refine ⟨N * (2 * E), fun δ hδ hδT => ?_⟩
  have hsd : s ≤ s + δ := by linarith
  have hM := h.master hs hsd hδT hA c
  have e1 : pm μ X A c (s + δ) - pm μ X A c s - δ * inflow q (pm μ X A) c s =
      ∫ r in s..(s + δ), (inflow q (pm μ X A) c r - inflow q (pm μ X A) c s) := by
    rw [intervalIntegral.integral_sub hM.1 intervalIntegrable_const, hM.2,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e1]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + δ)
    (f := fun r => inflow q (pm μ X A) c r - inflow q (pm μ X A) c s) (C := N * (2 * E) * δ)
    fun x hx => by
      rw [uIoc_of_le hsd] at hx
      refine (hin2 x ⟨hx.1.le, hx.2.trans hδT⟩).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hδ] at this
  refine this.trans (le_of_eq (by ring))

end Short

/-! ### Proposition 8.3 -/

theorem gen_lump {𝒞 𝒜 : Type} [Fintype 𝒞] [DecidableEq 𝒞] [Fintype 𝒜] [DecidableEq 𝒜]
    {q : 𝒞 → 𝒞 → ℝ} {q' : 𝒜 → 𝒜 → ℝ} {π : 𝒞 → 𝒜}
    (h : ∀ a d, a ≠ π d → outRate q π a d = q' a (π d)) (r : ℝ) (f : 𝒜 → ℝ) (d : 𝒞) :
    gen (fun c d _ => q c d) r (fun c => f (π c)) d = gen (fun a b _ => q' a b) r f (π d) := by
  unfold gen
  rw [Finset.sum_erase (f := fun c => q c d * (f (π c) - f (π d))) _ (by simp)]
  rw [← Finset.sum_fiberwise Finset.univ π]
  rw [← Finset.sum_erase (f := fun a => ∑ c ∈ Finset.univ.filter fun c => π c = a,
    q c d * (f (π c) - f (π d))) Finset.univ (a := π d) (Finset.sum_eq_zero fun c hc => by
      rw [(Finset.mem_filter.1 hc).2]; ring)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← h a d (Finset.ne_of_mem_erase ha), outRate, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [(Finset.mem_filter.1 hc).2]

theorem past_proj {𝒞 𝒜 Ω : Type} (X : ℝ → Ω → 𝒞) (π : 𝒞 → 𝒜) (s : ℝ) :
    past (fun t ω => π (X t ω)) s ≤ past X s := by
  refine iSup₂_le fun r hr => ?_
  rintro _ ⟨U, -, rfl⟩
  exact past_mem (X := X) hr (π ⁻¹' U)

theorem lump_of_crit {𝒞 𝒜 : Type} [Fintype 𝒞] [DecidableEq 𝒞] [Fintype 𝒜] [DecidableEq 𝒜]
    {q : 𝒞 → 𝒞 → ℝ} {π : 𝒞 → 𝒜} (hq : ∀ c d, 0 ≤ q c d)
    (h : ∀ a b, a ≠ b → ∀ d d', π d = b → π d' = b → outRate q π a d = outRate q π a d') :
    StrongLump q π := by
  classical
  let q' : 𝒜 → 𝒜 → ℝ := fun a b => if hb : ∃ d, π d = b then outRate q π a hb.choose else 0
  have hq' : ∀ a d, a ≠ π d → outRate q π a d = q' a (π d) := by
    intro a d had
    have hb : ∃ d', π d' = π d := ⟨d, rfl⟩
    simp only [q', dif_pos hb]
    exact h a (π d) had d _ rfl hb.choose_spec
  refine ⟨q', fun a b => ?_, ?_⟩
  · simp only [q']
    split_ifs
    · exact Finset.sum_nonneg fun c _ => hq _ _
    · exact le_rfl
  intro Ω _ μ _ T X hT hX
  refine ⟨fun t a => hX.measSet t {c | π c = a}, fun ω t ht => ?_, fun ω t ht => ?_,
    fun a b _ => ?_, fun f s t hs hst ht A hA => ?_⟩
  · filter_upwards [hX.rcont ω t ht] with s hs
    show π (X s ω) = π (X t ω)
    rw [hs]
  · obtain ⟨c, hc⟩ := hX.llim ω t ht
    refine ⟨π c, ?_⟩
    filter_upwards [hc] with s hs
    show π (X s ω) = π c
    rw [hs]
  · -- the occupation integrand is a finite sum of fine ones, obtained from the martingale problem
    sorry
  · have h1 := hX.mart (fun c => f (π c)) s t hs hst ht A (past_proj X π s A hA)
    simp only [gen_lump hq'] at h1
    exact h1
