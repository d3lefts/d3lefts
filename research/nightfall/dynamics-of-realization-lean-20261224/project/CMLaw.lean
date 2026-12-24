import CMS8
import DRP5
import DRP8
import DRP12

/-! # Event laws at two times: proofs -/

open MeasureTheory Set Filter Topology

namespace Nightfall.Monograph

open Nightfall.Realization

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

theorem _root_.Nightfall.Realization.JumpProcess.pm_cont (h : JumpProcess T q μ X) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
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
theorem _root_.Nightfall.Realization.JumpProcess.pm_deriv0 (h : JumpProcess T q μ X) {s : ℝ} (hs : 0 ≤ s) (hsT : s < T)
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

end Short

/-- Joint measurability of the occupation of a label, from right continuity. -/
theorem joint_meas {𝒜 Ω : Type} [DecidableEq 𝒜] [MeasurableSpace Ω] {T : ℝ} {μ : Measure Ω}
    [SFinite μ] {X : ℝ → Ω → 𝒜} (hm : ∀ t a, MeasurableSet {ω | X t ω = a})
    (hr : ∀ ω, ∀ t ∈ Ico 0 T, ∀ᶠ s in 𝓝[>] t, X s ω = X t ω) (b : 𝒜) :
    AEStronglyMeasurable (fun z : ℝ × Ω => if X z.1 z.2 = b then (1:ℝ) else 0)
      ((volume.restrict (Ioc 0 T)).prod μ) := by
  let k : ℕ → ℝ → ℕ := fun n t => ⌊t * 2 ^ n⌋₊ + 1
  let τ : ℕ → ℝ → ℝ := fun n t => (k n t : ℝ) / 2 ^ n
  have hk : ∀ n, Measurable (k n) := fun n =>
    (Nat.measurable_floor.comp (measurable_id.mul_const _)).add_const 1
  have hset : ∀ n, MeasurableSet {z : ℝ × Ω | X (τ n z.1) z.2 = b} := by
    intro n
    have : {z : ℝ × Ω | X (τ n z.1) z.2 = b} =
        ⋃ j : ℕ, (k n ⁻¹' {j}) ×ˢ {ω | X ((j : ℝ) / 2 ^ n) ω = b} := by
      ext ⟨t, ω⟩
      simp only [mem_setOf_eq, mem_iUnion, mem_prod, mem_preimage, mem_singleton_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨j, h1, h2⟩ => by subst h1; exact h2⟩
    rw [this]
    exact MeasurableSet.iUnion fun j => (hk n (measurableSet_singleton j)).prod (hm _ b)
  have hae : ∀ᵐ z ∂((volume.restrict (Ioc 0 T)).prod μ), z.1 ∈ Ico 0 T := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), t ∈ Ico 0 T := by
      have h0 : ∀ᵐ x : ℝ, x ≠ T := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h0] with t ht hne
      exact ⟨ht.1.le, lt_of_le_of_ne ht.2 hne⟩
    exact Measure.quasiMeasurePreserving_fst.ae h1
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n (z : ℝ × Ω) => if X (τ n z.1) z.2 = b then (1:ℝ) else 0) (fun n => ?_) ?_
  · exact (Measurable.ite (hset n) measurable_const measurable_const).aestronglyMeasurable
  · filter_upwards [hae] with z hz
    obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hr z.2 z.1 hz)
    have hu0 : z.1 < u := hu
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / (u - z.1)) (one_lt_two : (1:ℝ) < 2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hp : (0:ℝ) < 2 ^ n := by positivity
    have h2 : 1 / (u - z.1) < 2 ^ n :=
      hN.trans_le (pow_le_pow_right₀ one_le_two hn)
    rw [div_lt_iff₀ (sub_pos.2 hu0)] at h2
    have a1 : z.1 < τ n z.1 := by
      show z.1 < _ / _
      rw [lt_div_iff₀ hp]
      have := Nat.lt_floor_add_one (z.1 * 2 ^ n)
      simpa [k] using this
    have a2 : τ n z.1 < u := by
      show _ / _ < u
      rw [div_lt_iff₀ hp]
      have := Nat.floor_le (mul_nonneg hz.1 hp.le)
      simp only [k]; push_cast; nlinarith
    have : X (τ n z.1) z.2 = X z.1 z.2 := hu' ⟨a1, a2⟩
    rw [this]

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
  · have h1 : Integrable (fun z : ℝ × Ω => if π (X z.1 z.2) = b then (1:ℝ) else 0)
        ((volume.restrict (Ioc 0 T)).prod μ) := by
      have hm := joint_meas (T := T) (μ := μ) (X := fun t ω => π (X t ω))
        (fun t a => hX.measSet t {c | π c = a}) (fun ω t ht => by
          filter_upwards [hX.rcont ω t ht] with s hs
          show π (X s ω) = π (X t ω)
          rw [hs]) b
      refine Integrable.of_bound hm 1 (Eventually.of_forall fun z => ?_)
      split_ifs <;> simp
    exact h1.const_mul (q' a b)
  · have h1 := hX.mart (fun c => f (π c)) s t hs hst ht A (past_proj X π s A hA)
    simp only [gen_lump hq'] at h1
    exact h1

theorem measSum {𝒞 𝒜 Ω : Type} [Fintype 𝒞] [DecidableEq 𝒜] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ → Ω → 𝒞} (h : ∀ t c, MeasurableSet {ω | X t ω = c})
    (π : 𝒞 → 𝒜) (t : ℝ) (a : 𝒜) : μ.real {ω | π (X t ω) = a} =
      ∑ c ∈ Finset.univ.filter fun c => π c = a, μ.real {ω | X t ω = c} := by
  have e : {ω | π (X t ω) = a} =
      ⋃ c ∈ Finset.univ.filter fun c => π c = a, {ω | X t ω = c} := by ext ω; simp
  rw [e, measureReal_biUnion_finset]
  · intro c _ d _ hcd
    refine Set.disjoint_left.2 fun ω h1 h2 => hcd ?_
    exact (show X t ω = c from h1).symm.trans h2
  · intro c _; exact h t c



/-! ### Short-time law of a projected process -/

section Slope
variable {𝒞 𝒜 Ω : Type} [Fintype 𝒞] [DecidableEq 𝒞] [Fintype 𝒜] [DecidableEq 𝒜]
  [MeasurableSpace Ω] {T : ℝ} {q : 𝒞 → 𝒞 → ℝ → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℝ → Ω → 𝒞}

theorem proj_deriv (h : JumpProcess T q μ X) {s : ℝ} (hs : 0 ≤ s) (hsT : s < T)
    (hq : ∀ c d, c ≠ d → ContinuousWithinAt (q c d) (Icc s T) s) {A : Set Ω}
    (hA : MeasurableSet[past X s] A) (π : 𝒞 → 𝒜) (a : 𝒜) :
    HasDerivWithinAt (fun t => μ.real (A ∩ {ω | π (X t ω) = a}))
      (∑ c ∈ Finset.univ.filter fun c => π c = a, inflow q (pm μ X A) c s) (Icc s T) s := by
  have h1 : HasDerivWithinAt (fun t => ∑ c ∈ Finset.univ.filter fun c => π c = a, pm μ X A c t)
      (∑ c ∈ Finset.univ.filter fun c => π c = a, inflow q (pm μ X A) c s) (Icc s T) s :=
    HasDerivWithinAt.fun_sum fun c _ => h.pm_deriv0 hs hsT hq hA c
  have e : ∀ t, μ.real (A ∩ {ω | π (X t ω) = a}) =
      ∑ c ∈ Finset.univ.filter fun c => π c = a, pm μ X A c t := fun t =>
    h.sum_pm (h.past_le s _ hA) t {c | π c = a}
  exact h1.congr (fun t _ => e t) (e s)

theorem deriv_tend {f : ℝ → ℝ} {f' s T : ℝ} (hsT : s < T)
    (h : HasDerivWithinAt f f' (Icc s T) s) :
    Tendsto (fun δ => (f (s + δ) - f s) / δ) (𝓝[>] 0) (𝓝 f') := by
  have h2 : HasDerivWithinAt (fun δ => f (s + δ) - f s) f' (Icc 0 (T - s)) 0 := by
    have h3 : HasDerivWithinAt (fun δ : ℝ => s + δ) 1 (Icc 0 (T - s)) 0 :=
      (hasDerivWithinAt_id 0 _).const_add s
    have h4 : HasDerivWithinAt f f' (Icc s T) (s + 0) := by rwa [add_zero]
    have := h4.scomp (0:ℝ) h3 (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [one_smul] at this
    exact this.sub_const _
  refine (slope_lim (sub_pos.2 hsT) h2 (by simp)).congr fun δ => ?_
  rw [smul_eq_mul, inv_mul_eq_div]

/-- Off the diagonal the pair law grows at the projected traffic. -/
theorem pair_off {t : ℝ} {F : 𝒞 → 𝒞 → ℝ} (h : LocalTraffic μ X t F) (π : 𝒞 → 𝒜) {a b : 𝒜}
    (hab : a ≠ b) : Tendsto (fun δ => pairLaw μ (fun s ω => π (X s ω)) t δ a b / δ) (𝓝[>] 0)
      (𝓝 (agg π F a b)) := by
  obtain ⟨T, q, ht, htT, hX, hq, hF⟩ := h.ex
  let A : Set Ω := {ω | X t ω ∈ {d | π d = b}}
  have hA : MeasurableSet[past X t] A := past_mem (X := X) (r := t) ⟨ht, le_rfl⟩ _
  have h1 := deriv_tend htT (proj_deriv hX ht htT hq hA π a)
  have h0 : μ.real (A ∩ {ω | π (X t ω) = a}) = 0 := by
    have : A ∩ {ω | π (X t ω) = a} = ∅ := by
      ext ω; constructor
      · rintro ⟨h1, h2⟩
        exact hab ((show π (X t ω) = a from h2).symm.trans h1)
      · intro h; exact h.elim
    rw [this]; simp
  have hv : ∀ d, pm μ X A d t = if π d = b then μ.real {ω | X t ω = d} else 0 := by
    intro d
    split_ifs with hd
    · rw [pm]; congr 1; ext ω
      exact ⟨fun h => h.2, fun h => ⟨show π (X t ω) = b by rw [show X t ω = d from h, hd], h⟩⟩
    · have : A ∩ {ω | X t ω = d} = ∅ := by
        ext ω; constructor
        · rintro ⟨h1, h2⟩
          exact hd (by rw [← show X t ω = d from h2]; exact h1)
        · intro h; exact h.elim
      rw [pm, this]; simp
  have h2 : (∑ c ∈ Finset.univ.filter fun c => π c = a, inflow q (pm μ X A) c t) =
      agg π F a b := by
    unfold agg
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : π c = a
    · rw [if_pos hc]
      unfold inflow
      rw [Finset.sum_erase (f := fun d => q c d t * pm μ X A d t - q d c t * pm μ X A c t)
        Finset.univ (sub_self _)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hv c, if_neg (fun e => hab (hc.symm.trans e)), mul_zero, sub_zero, hv d]
      by_cases hd : π d = b
      · rw [if_pos hd, if_pos ⟨hc, hd⟩, hF c d fun e => hab (by rw [← hc, ← hd, e])]
      · rw [if_neg hd, if_neg fun h => hd h.2, mul_zero]
    · rw [if_neg hc]
      exact (Finset.sum_eq_zero fun d _ => if_neg fun h => hc h.1).symm
  rw [h2] at h1
  refine h1.congr fun δ => ?_
  rw [h0, sub_zero]; rfl

theorem pair_total (hm : ∀ t c, MeasurableSet {ω | X t ω = c}) (t δ : ℝ) (b : 𝒞) :
    ∑ a, pairLaw μ X t δ a b = μ.real {ω | X t ω = b} := by
  have h : {ω | X t ω = b} = ⋃ a ∈ (Finset.univ : Finset 𝒞), {ω | X t ω = b ∧ X (t + δ) ω = a} := by
    ext ω; simp
  rw [h, measureReal_biUnion_finset]
  · rfl
  · intro a _ a' _ haa
    refine Set.disjoint_left.2 fun ω h1 h2 => haa ?_
    exact (show X (t + δ) ω = a from h1.2).symm.trans h2.2
  · intro a _; exact (hm t b).inter (hm (t + δ) a)

end Slope

/-- The total variation slope of two pair laws with a common first marginal. -/
theorem tv_slope {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {L L' : ℝ → 𝒜 → 𝒜 → ℝ}
    {D : 𝒜 → 𝒜 → ℝ}
    (h : ∀ a b, a ≠ b → Tendsto (fun δ => (L δ a b - L' δ a b) / δ) (𝓝[>] 0) (𝓝 (D a b)))
    (hs : ∀ δ b, ∑ a, L δ a b = ∑ a, L' δ a b) :
    Tendsto (fun δ => tvPair (L δ) (L' δ) / δ) (𝓝[>] 0)
      (𝓝 (1 / 2 * (∑ b, ∑ a ∈ Finset.univ.erase b, |D a b| +
        ∑ b, |∑ a ∈ Finset.univ.erase b, D a b|))) := by
  have hd : ∀ δ b, (L δ b b - L' δ b b) / δ =
      -∑ a ∈ Finset.univ.erase b, (L δ a b - L' δ a b) / δ := by
    intro δ b
    have h1 := hs δ b
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
      ← Finset.add_sum_erase _ (fun a => L' δ a b) (Finset.mem_univ b)] at h1
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← neg_div]
    congr 1; linarith
  have h1 : Tendsto (fun δ => 1 / 2 * (∑ b, ∑ a ∈ Finset.univ.erase b, |(L δ a b - L' δ a b) / δ| +
      ∑ b, |∑ a ∈ Finset.univ.erase b, (L δ a b - L' δ a b) / δ|)) (𝓝[>] 0)
      (𝓝 (1 / 2 * (∑ b, ∑ a ∈ Finset.univ.erase b, |D a b| +
        ∑ b, |∑ a ∈ Finset.univ.erase b, D a b|))) := by
    refine Tendsto.const_mul _ (Tendsto.add (tend_fsum _ fun b _ => tend_fsum _ fun a ha => ?_)
      (tend_fsum _ fun b _ => (tend_fsum _ fun a ha => ?_).abs))
    · exact (h a b (Finset.ne_of_mem_erase ha)).abs
    · exact h a b (Finset.ne_of_mem_erase ha)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : (0:ℝ) < δ := hδ
  unfold tvPair
  rw [Finset.sum_comm, mul_div_assoc, Finset.sum_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.add_sum_erase _ (fun a => |L δ a b - L' δ a b|) (Finset.mem_univ b), add_div,
    Finset.sum_div, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [abs_div, abs_of_pos hδ0]
  · rw [← abs_neg, ← hd, abs_div, abs_of_pos hδ0]

theorem LocalTraffic.meas {𝒞 Ω : Type} [Fintype 𝒞] [DecidableEq 𝒞] [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℝ → Ω → 𝒞} {t : ℝ} {F : 𝒞 → 𝒞 → ℝ} (h : LocalTraffic μ X t F) :
    ∀ t c, MeasurableSet {ω | X t ω = c} := by
  obtain ⟨T, q, -, -, hX, -, -⟩ := h.ex
  exact hX.meas

theorem proj_meas {𝒞 𝒜 Ω : Type} [Fintype 𝒞] [MeasurableSpace Ω] {X : ℝ → Ω → 𝒞}
    (h : ∀ t c, MeasurableSet {ω | X t ω = c}) (π : 𝒞 → 𝒜) (t : ℝ) (a : 𝒜) :
    MeasurableSet {ω | π (X t ω) = a} := by
  have : {ω | π (X t ω) = a} = ⋃ c ∈ {c | π c = a}, {ω | X t ω = c} := by ext ω; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun c _ => h t c

theorem agg_id {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → 𝒜 → ℝ) (a b : 𝒜) :
    agg (fun x => x) F a b = F a b := by
  unfold agg
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro d _ hd; simp [hd]
  · simp
  · intro c _ hc; simp [hc]
  · simp

theorem proof_8_4 : claim_8_4 := by
  intro 𝒞 𝒜 Ω Ω' _ _ _ _ _ _ μ ν _ _ X Y t t' π J S hJ hS h0 h1 h2 h3 L L'
  have hoff : ∀ a b, a ≠ b → Tendsto (fun δ => (L δ a b - L' δ a b) / δ) (𝓝[>] 0)
      (𝓝 (agg π S a b + Gam π J a b)) := by
    intro a b hab
    have a1 := (pair_off h1 π hab).sub (pair_off h2 (fun x => x) hab)
    rw [agg_id] at a1
    have e : agg π (fun c d => jpos J c d + S c d) a b - jpos (agg π J) a b =
        agg π S a b + Gam π J a b := by
      show agg π (fun c d => posPart' J c d + S c d) a b - max (agg π J a b) 0 = _
      rw [agg_add, agg_pos]; ring
    rw [e] at a1
    exact a1.congr fun δ => (sub_div _ _ _).symm
  refine ⟨hoff, ?_⟩
  have hs : ∀ δ b, ∑ a, L δ a b = ∑ a, L' δ a b := fun δ b => by
    rw [pair_total (proj_meas h1.meas π), pair_total h2.meas, h3]
  have h4 := tv_slope hoff hs
  have hpos : ∀ a b, 0 ≤ agg π S a b + Gam π J a b := fun a b =>
    add_nonneg (agg_nonneg π h0 a b) (gam_nonneg π J a b)
  have e : 1 / 2 * (∑ b, ∑ a ∈ Finset.univ.erase b, |agg π S a b + Gam π J a b| +
      ∑ b, |∑ a ∈ Finset.univ.erase b, (agg π S a b + Gam π J a b)|) =
      ∑ b, ∑ a ∈ Finset.univ.erase b, (agg π S a b + Gam π J a b) := by
    have e1 : ∀ b, |∑ a ∈ Finset.univ.erase b, (agg π S a b + Gam π J a b)| =
        ∑ a ∈ Finset.univ.erase b, (agg π S a b + Gam π J a b) := fun b =>
      abs_of_nonneg (Finset.sum_nonneg fun a _ => hpos a b)
    simp only [abs_of_nonneg (hpos _ _), e1]; ring
  rwa [e] at h4

theorem proof_8_5 : claim_8_5 := by
  intro 𝒞 𝒜 Ω Ω' _ _ _ _ _ _ μ ν _ _ X Y t t' π J S S' h1 h2 h3 L L' Δ lim
  have hΔ : ∀ a b, Δ a b = agg π S a b - agg π S' a b := by
    intro a b
    show agg π (fun c d => S c d - S' c d) a b = _
    unfold agg
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have hoff : ∀ a b, a ≠ b → Tendsto (fun δ => (L δ a b - L' δ a b) / δ) (𝓝[>] 0)
      (𝓝 (Δ a b)) := by
    intro a b hab
    have a1 := (pair_off h1 π hab).sub (pair_off h2 π hab)
    have e : agg π (fun c d => jpos J c d + S c d) a b - agg π (fun c d => jpos J c d + S' c d) a b =
        Δ a b := by rw [agg_add, agg_add, hΔ]; ring
    rw [e] at a1
    exact a1.congr fun δ => (sub_div _ _ _).symm
  have hs : ∀ δ b, ∑ a, L δ a b = ∑ a, L' δ a b := fun δ b => by
    rw [pair_total (proj_meas h1.meas π), pair_total (proj_meas h2.meas π)]
    have e1 := measSum h1.meas π t b (μ := μ)
    have e2 := measSum h2.meas π t' b (μ := ν)
    rw [e1, e2]
    exact Finset.sum_congr rfl fun c _ => (h3 c).symm
  refine ⟨tv_slope hoff hs, ⟨fun h a b hab => ?_, fun h => ?_⟩⟩
  · have p1 : 0 ≤ ∑ b, ∑ a ∈ Finset.univ.erase b, |Δ a b| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have p2 : 0 ≤ ∑ b, |∑ a ∈ Finset.univ.erase b, Δ a b| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have p3 : ∑ b, ∑ a ∈ Finset.univ.erase b, |Δ a b| = 0 := by
      have h' : 1 / 2 * (∑ b, ∑ a ∈ Finset.univ.erase b, |Δ a b| +
        ∑ b, |∑ a ∈ Finset.univ.erase b, Δ a b|) = 0 := h
      linarith
    have p4 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _).1 p3 b (Finset.mem_univ b)
    have p5 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => abs_nonneg _).1 p4 a
      (Finset.mem_erase.2 ⟨hab, Finset.mem_univ a⟩)
    have := abs_eq_zero.1 p5
    rw [hΔ] at this
    linarith
  · have hz : ∀ b, ∀ a ∈ Finset.univ.erase b, Δ a b = 0 := fun b a ha => by
      rw [hΔ, h a b (Finset.ne_of_mem_erase ha), sub_self]
    have z1 : ∑ b, ∑ a ∈ Finset.univ.erase b, |Δ a b| = 0 :=
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a ha => by rw [hz b a ha, abs_zero]
    have z2 : ∑ b, |∑ a ∈ Finset.univ.erase b, Δ a b| = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [Finset.sum_eq_zero (hz b), abs_zero]
    show 1 / 2 * (_ + _) = (0:ℝ)
    rw [z1, z2]; ring

theorem proof_10_4 : claim_10_4 := by
  intro 𝒞 Ω Ω' _ _ _ _ μ ν _ _ X Y t t' α J hα h1 h2 h3 lim
  have hoff : ∀ a b, a ≠ b → Tendsto (fun δ => (pairLaw μ X t δ a b - pairLaw ν Y t' δ a b) / δ)
      (𝓝[>] 0) (𝓝 (α * |J a b|)) := by
    intro a b hab
    have a1 := (pair_off h1 (fun x => x) hab).sub (pair_off h2 (fun x => x) hab)
    rw [agg_id, agg_id] at a1
    have e : fal α (J a b) - fal 0 (J a b) = α * |J a b| := by unfold fal; ring
    rw [e] at a1
    exact a1.congr fun δ => (sub_div _ _ _).symm
  have h4 := tv_slope hoff fun δ b => by rw [pair_total h1.meas, pair_total h2.meas, h3]
  have hp : ∀ a b, 0 ≤ α * |J a b| := fun a b => mul_nonneg hα (abs_nonneg _)
  have e : 1 / 2 * (∑ b, ∑ a ∈ Finset.univ.erase b, |α * |J a b|| +
      ∑ b, |∑ a ∈ Finset.univ.erase b, α * |J a b||) = lim := by
    have e1 : ∀ b, |∑ a ∈ Finset.univ.erase b, α * |J a b|| =
        ∑ a ∈ Finset.univ.erase b, α * |J a b| := fun b =>
      abs_of_nonneg (Finset.sum_nonneg fun a _ => hp a b)
    show _ = α * ∑ d, ∑ c ∈ Finset.univ.erase d, |J c d|
    simp only [abs_of_nonneg (hp _ _), e1, ← Finset.mul_sum]; ring
  rw [e] at h4
  refine ⟨h4, fun ⟨c, d, hcd, hne⟩ hα0 => mul_pos hα0 ?_⟩
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    ⟨d, Finset.mem_univ d, ?_⟩
  exact Finset.sum_pos' (fun _ _ => abs_nonneg _)
    ⟨c, Finset.mem_erase.2 ⟨hcd, Finset.mem_univ c⟩, abs_pos.2 hne⟩

/-! ### Lumpability -/

theorem proof_8_lump : claim_8_lump := by
  intro 𝒞 𝒜 _ _ _ _ q π hq crit
  refine ⟨fun h => lump_of_crit hq h, fun hex ⟨q', _, hL⟩ => ?_⟩
  have key : ∀ a b, a ≠ b → ∀ d, π d = b → outRate q π a d = q' a b := by
    intro a b hab d hd
    let K : ℝ := ∑ c, ∑ d, q c d
    have hK : ∀ c d, q c d ≤ K := fun c d =>
      (Finset.single_le_sum (f := fun d => q c d) (fun d _ => hq c d) (Finset.mem_univ d)).trans
        (Finset.single_le_sum (f := fun c => ∑ d, q c d)
          (fun c _ => Finset.sum_nonneg fun d _ => hq c d) (Finset.mem_univ c))
    obtain ⟨Ω, _, μ, _, X, hX, hi⟩ := hex 𝒞 1 K (fun c d _ => q c d)
      (fun c => if c = d then 1 else 0) one_pos
      (fun c d _ => ⟨measurable_const, fun _ _ => ⟨hq c d, hK c d⟩⟩)
      (fun c => by split_ifs <;> norm_num) (by simp)
    have hY := hL Ω μ 1 X one_pos hX
    have d1 := proj_deriv hX le_rfl one_pos (fun _ _ _ => continuousWithinAt_const)
      (A := univ) MeasurableSet.univ π a
    have d2 := proj_deriv hY le_rfl one_pos (fun _ _ _ => continuousWithinAt_const)
      (A := univ) MeasurableSet.univ (fun x => x) a
    have hd' := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ d1 d2
    have v1 : ∀ c, pm μ X univ c 0 = if c = d then 1 else 0 := fun c => by rw [pm_univ, hi]
    have v2 : ∀ x, pm μ (fun t ω => π (X t ω)) univ x 0 = if x = b then 1 else 0 := by
      intro x
      rw [pm_univ, measSum hX.meas π 0 x]
      simp only [hi]
      rw [Finset.sum_ite_eq']
      refine if_congr ?_ rfl rfl
      rw [Finset.mem_filter, hd]
      exact ⟨fun h => h.2.symm, fun h => ⟨Finset.mem_univ _, h.symm⟩⟩
    have e2 : (∑ c ∈ Finset.univ.filter fun c => c = a,
        inflow (fun a b _ => q' a b) (pm μ (fun t ω => π (X t ω)) univ) c 0) = q' a b := by
      rw [Finset.filter_eq', if_pos (Finset.mem_univ a), Finset.sum_singleton]
      unfold inflow
      rw [Finset.sum_eq_single b]
      · rw [v2, v2, if_pos rfl, if_neg hab]; ring
      · intro x _ hx; rw [v2, v2, if_neg hx, if_neg hab]; ring
      · intro h; exact absurd (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ b⟩) h
    have e1 : (∑ c ∈ Finset.univ.filter fun c => π c = a,
        inflow (fun c d _ => q c d) (pm μ X univ) c 0) = outRate q π a d := by
      unfold outRate
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcd : c ≠ d := fun e => hab (by rw [← (Finset.mem_filter.1 hc).2, e, hd])
      unfold inflow
      rw [Finset.sum_eq_single d]
      · rw [v1, v1, if_pos rfl, if_neg hcd]; ring
      · intro x _ hx; rw [v1, v1, if_neg hx, if_neg hcd]; ring
      · intro h; exact absurd (Finset.mem_erase.2 ⟨Ne.symm hcd, Finset.mem_univ d⟩) h
    rw [← e1, ← e2]; exact hd'
  intro a b hab d d' hd hd'
  rw [key a b hab d hd, key a b hab d' hd']

/-! ### The three-cell circulation -/

theorem proof_8_3 : claim_8_3 := by
  intro ħ b hħ hb J w
  have hs : Real.sqrt (1 / 3) * Real.sqrt (1 / 3) = 1 / 3 := Real.mul_self_sqrt (by norm_num)
  have hH : ∀ c d, cycH ħ b c d = ((3 * ħ * b / 2 : ℝ) : ℂ) * Complex.I *
      (if c = d + 1 then 1 else if d = c + 1 then -1 else 0) := fun c d => rfl
  have hu : ∀ c, unif3 c = ((Real.sqrt (1 / 3) : ℝ) : ℂ) := fun c => rfl
  have hw : ∀ c, w c = 1 / 3 := by
    intro c
    show bornW _ _ _ = _
    rw [cell_born, hu, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two, hs]
  have hrow : ∀ c, ∑ d, cycH ħ b c d = 0 := by
    intro c
    simp only [hH, ← Finset.mul_sum]
    rw [Fin.sum_univ_three]
    fin_cases c <;> simp
  have hJ : ∀ c d, J c d = if c = d + 1 then b else if d = c + 1 then -b else 0 := by
    intro c d
    show curr _ _ _ _ _ _ = _
    rw [cell_curr, hu, hu, hH, Complex.conj_ofReal]
    have e : ∀ x : ℝ, ((Real.sqrt (1 / 3) : ℝ) : ℂ) * (((3 * ħ * b / 2 : ℝ) : ℂ) * Complex.I * (x : ℂ) *
        ((Real.sqrt (1 / 3) : ℝ) : ℂ)) = ((ħ * b / 2 * x : ℝ) : ℂ) * Complex.I := by
      intro x
      have : ((Real.sqrt (1 / 3) : ℝ) : ℂ) * ((Real.sqrt (1 / 3) : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hs]
      calc _ = (((Real.sqrt (1 / 3) : ℝ) : ℂ) * ((Real.sqrt (1 / 3) : ℝ) : ℂ)) *
            ((3 * ħ * b / 2 : ℝ) : ℂ) * (x : ℂ) * Complex.I := by ring
        _ = _ := by rw [this]; push_cast; ring
    split_ifs
    · have := e 1
      rw [Complex.ofReal_one] at this
      rw [this, Complex.im_ofReal_mul, Complex.I_im]; field_simp
    · have := e (-1)
      rw [Complex.ofReal_neg, Complex.ofReal_one] at this
      rw [this, Complex.im_ofReal_mul, Complex.I_im]; field_simp
    · simp
  have hanti : ∀ c d, J c d = -J d c := by
    intro c d; rw [hJ, hJ]
    fin_cases c <;> fin_cases d <;> simp
  have hpos : ∀ c d, jpos J c d = if c = d + 1 then b else 0 := by
    intro c d
    show max (J c d) 0 = _
    rw [hJ]
    split_ifs
    · exact max_eq_left hb.le
    · exact max_eq_right (by linarith)
    · exact max_self 0
  have hagg : ∀ (M : Fin 3 → Fin 3 → ℝ), agg merge M 0 1 = M 0 2 + M 1 2 ∧
      agg merge M 1 0 = M 2 0 + M 2 1 ∧ agg merge M 1 1 = M 2 2 ∧
      agg merge M 0 0 = M 0 0 + M 0 1 + (M 1 0 + M 1 1) := by
    intro M
    unfold agg
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_three, merge]
  have hz : ∀ x y, agg merge J x y = 0 := by
    obtain ⟨h1, h2, h3, h4⟩ := hagg J
    intro x y
    fin_cases x <;> fin_cases y
    · refine h4.trans ?_; simp [hJ]
    · refine h1.trans ?_; simp [hJ]
    · refine h2.trans ?_; simp [hJ]
    · refine h3.trans ?_; simp [hJ]
  have hp01 : agg merge (jpos J) 0 1 = b := by rw [(hagg _).1, hpos, hpos]; simp
  have hp10 : agg merge (jpos J) 1 0 = b := by rw [(hagg _).2.1, hpos, hpos]; simp
  refine ⟨?_, hrow, ?_, hw, hJ, ?_, hz, hp01, hp10, ?_, ?_, ?_⟩
  · ext c d
    show star (cycH ħ b d c) = cycH ħ b c d
    rw [hH, hH]
    fin_cases c <;> fin_cases d <;> simp
  · ext c
    rw [matOp_apply]
    simp only [hu]
    rw [← Finset.sum_mul, hrow, zero_mul]; rfl
  · intro c d
    rw [hpos, hw]; unfold cycRate
    split_ifs
    · field_simp
    · simp
  · have h1 := agg_pos merge J 0 1
    have h2 : agg merge (posPart' J) 0 1 = b := hp01
    rw [h2, hz, max_self, zero_add] at h1
    exact h1.symm
  · intro Ω _ μ _ T X hT hX hi
    have h3b : 0 < 3 * b := by linarith
    have hunif : ∀ t ∈ Icc 0 T, ∀ c, μ.real {ω | X t ω = c} = 1 / 3 := by
      intro t ht c
      rw [← pm_univ]
      have hbd : ∀ c d, c ≠ d → ∀ t ∈ Icc 0 T, 0 ≤ cycRate (3 * b) c d t ∧
          cycRate (3 * b) c d t ≤ 3 * b := by
        intro c d _ t _
        unfold cycRate; split_ifs
        · exact ⟨h3b.le, le_rfl⟩
        · exact ⟨le_rfl, h3b.le⟩
      refine forward_unique_bdd hT.le hbd (fun _ => 1 / 3) (pm μ X univ) (fun _ _ => 1 / 3)
        (hX.forward hT.le) ?_ (fun c => by rw [pm_univ, hi]) (fun _ => rfl) t ht c
      have hz : ∀ c t, inflow (cycRate (3 * b)) (fun _ _ => (1 / 3 : ℝ)) c t = 0 := by
        intro c t
        obtain ⟨h0, h1, h2⟩ := cyc_inflow (3 * b) (fun _ _ => (1 / 3 : ℝ)) t
        fin_cases c
        · exact h0.trans (by ring)
        · exact h1.trans (by ring)
        · exact h2.trans (by ring)
      refine forward_of_integral hT.le fun c => ?_
      have : inflow (cycRate (3 * b)) (fun _ _ => (1 / 3 : ℝ)) c = fun _ => 0 :=
        funext fun t => hz c t
      rw [this]
      exact ⟨intervalIntegrable_const, fun t _ => by simp⟩
    refine ⟨hunif, fun x y hxy => ?_⟩
    have hloc : LocalTraffic μ X 0 (jpos J) := ⟨T, cycRate (3 * b), le_rfl, hT, hX,
      fun c d _ => by unfold cycRate; exact continuousWithinAt_const, fun c d _ => by
        rw [hi, hpos]; unfold cycRate; split_ifs
        · field_simp
        · simp⟩
    have h1 := pair_off hloc merge hxy
    have h2 : agg merge (jpos J) x y = b := by
      fin_cases x <;> fin_cases y
      · exact absurd rfl hxy
      · exact hp01
      · exact hp10
      · exact absurd rfl hxy
    rwa [h2] at h1
  · intro Ω _ μ _ T Y hT hY
    have hq : (fun (x y : Fin 2) (_ : ℝ) => max (agg merge J x y) 0 /
        agg merge (fun c d => if c = d then w d else 0) y y) = fun _ _ _ => 0 := by
      funext x y _
      rw [hz, max_self, zero_div]
    rw [hq] at hY
    have hz : ∀ c : Fin 2, μ ({ω | Y 0 ω ∈ ({c} : Finset (Fin 2))} ∩
        {ω | ∃ s ∈ Icc 0 T, Y s ω ∉ ({c} : Finset (Fin 2))}) = 0 := by
      intro c
      have h1 := hY.exit_le (fun _ _ _ _ _ => le_rfl) {c} (t := T) ⟨hT.le, le_rfl⟩
      have h2 : ∫ r in (0:ℝ)..T, cross (fun (_ _ : Fin 2) (_ : ℝ) => (0:ℝ)) μ Y {c} r = 0 := by
        simp [cross]
      rw [h2] at h1
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h1 measureReal_nonneg)
    filter_upwards [ae_all_iff.2 fun c => measure_eq_zero_iff_ae_notMem.1 (hz c)] with ω hω t ht
    by_contra h
    exact hω (Y 0 ω) ⟨Finset.mem_singleton_self _, t, ht, fun h' => h (Finset.mem_singleton.1 h')⟩

end Nightfall.Monograph
