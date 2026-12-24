import DRS5
import DRAC

/-! # The jump process: master identity, Born equivariance, Markov property -/

open MeasureTheory Set Filter Topology

namespace Nightfall.Realization

variable {𝒞 Ω : Type} [Fintype 𝒞] [DecidableEq 𝒞]

/-! ### Forward equation in integral form -/

theorem forward_integral {T : ℝ} (hT : 0 ≤ T) {q : 𝒞 → 𝒞 → ℝ → ℝ} {ν : 𝒞 → ℝ → ℝ}
    (h : IsForward T q ν) (c : 𝒞) : IntervalIntegrable (inflow q ν c) volume 0 T ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∫ r in s..t, inflow q ν c r = ν c t - ν c s :=
  ac_integral hT (h c).1 (h c).2

theorem forward_of_integral {T : ℝ} (hT : 0 ≤ T) {q : 𝒞 → 𝒞 → ℝ → ℝ} {ν : 𝒞 → ℝ → ℝ}
    (h : ∀ c, IntervalIntegrable (inflow q ν c) volume 0 T ∧
      ∀ t ∈ Icc 0 T, ν c t = ν c 0 + ∫ r in (0:ℝ)..t, inflow q ν c r) : IsForward T q ν :=
  fun c => ac_of_integral hT (h c).1 (h c).2

/-! ### The realized past -/

section Process
variable [mΩ : MeasurableSpace Ω] {T : ℝ} {q : 𝒞 → 𝒞 → ℝ → ℝ} {μ : Measure Ω} {X : ℝ → Ω → 𝒞}

theorem past_mono {s t : ℝ} (h : s ≤ t) : past X s ≤ past X t :=
  iSup₂_le fun r hr => le_iSup₂_of_le r ⟨hr.1, hr.2.trans h⟩ le_rfl

theorem past_mem {s r : ℝ} (hr : r ∈ Icc 0 s) (U : Set 𝒞) :
    MeasurableSet[past X s] {ω | X r ω ∈ U} := by
  have h1 : MeasurableSpace.comap (X r) ⊤ ≤ past X s :=
    le_iSup₂_of_le (f := fun r (_ : r ∈ Icc 0 s) => MeasurableSpace.comap (X r) ⊤) r hr le_rfl
  exact h1 _ ⟨U, trivial, rfl⟩

theorem JumpProcess.measSet (h : JumpProcess T q μ X) (t : ℝ) (U : Set 𝒞) :
    MeasurableSet {ω | X t ω ∈ U} := by
  have : {ω | X t ω ∈ U} = ⋃ c ∈ U, {ω | X t ω = c} := by ext ω; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.toFinite U).countable fun c _ => h.meas t c

theorem JumpProcess.past_le (h : JumpProcess T q μ X) (s : ℝ) : past X s ≤ mΩ := by
  refine iSup₂_le fun r _ => ?_
  rintro _ ⟨U, -, rfl⟩
  exact h.measSet r U

/-- `μ(A ∩ {X_t = c})`. -/
noncomputable def pm (μ : Measure Ω) (X : ℝ → Ω → 𝒞) (A : Set Ω) (c : 𝒞) (t : ℝ) : ℝ :=
  μ.real (A ∩ {ω | X t ω = c})

variable [IsProbabilityMeasure μ]

theorem pm_nonneg (A : Set Ω) (c : 𝒞) (t : ℝ) : 0 ≤ pm μ X A c t := measureReal_nonneg

theorem JumpProcess.sum_pm (h : JumpProcess T q μ X) {A : Set Ω} (hA : MeasurableSet A) (t : ℝ)
    (U : Set 𝒞) [DecidablePred (· ∈ U)] :
    μ.real (A ∩ {ω | X t ω ∈ U}) = ∑ c ∈ Finset.univ.filter (· ∈ U), pm μ X A c t := by
  have e : A ∩ {ω | X t ω ∈ U} =
      ⋃ c ∈ Finset.univ.filter (· ∈ U), A ∩ {ω | X t ω = c} := by
    ext ω; simp
  rw [e, measureReal_biUnion_finset]
  · rfl
  · intro c _ d _ hcd
    refine Set.disjoint_left.2 fun ω h1 h2 => hcd ?_
    exact h1.2.symm.trans h2.2
  · intro c _; exact hA.inter (h.meas t c)

theorem JumpProcess.sum_pm_univ (h : JumpProcess T q μ X) {A : Set Ω} (hA : MeasurableSet A)
    (t : ℝ) : ∑ c, pm μ X A c t = μ.real A := by
  have := h.sum_pm hA t Set.univ
  simpa using this.symm

/-- The integrand of the martingale problem for the indicator of `c`. -/
def gInd (q : 𝒞 → 𝒞 → ℝ → ℝ) (X : ℝ → Ω → 𝒞) (c : 𝒞) (z : ℝ × Ω) : ℝ :=
  ∑ d ∈ Finset.univ.erase c, (q c d z.1 * (if X z.1 z.2 = d then 1 else 0) -
    q d c z.1 * if X z.1 z.2 = c then 1 else 0)

theorem gen_ind (q : 𝒞 → 𝒞 → ℝ → ℝ) (r : ℝ) (c x : 𝒞) :
    gen q r (fun y => if y = c then 1 else 0) x =
      ∑ d ∈ Finset.univ.erase c, (q c d r * (if x = d then 1 else 0) -
        q d c r * if x = c then 1 else 0) := by
  unfold gen
  by_cases h : x = c
  · subst h
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d ≠ x := Finset.ne_of_mem_erase hd
    rw [if_neg hd', if_neg hd'.symm, if_pos rfl, if_pos rfl]; ring
  · rw [Finset.sum_eq_single c, Finset.sum_eq_single x]
    · simp [h]
    · intro d _ hd; simp [Ne.symm hd, h]
    · intro hx; simp [h] at hx
    · intro d _ hd; simp [hd, h]
    · intro hx; simp [Ne.symm h] at hx

theorem JumpProcess.gInd_int (h : JumpProcess T q μ X) (c : 𝒞) :
    Integrable (gInd q X c) ((volume.restrict (Ioc 0 T)).prod μ) := by
  unfold gInd
  refine integrable_finset_sum _ fun d hd => ?_
  have hd' : d ≠ c := Finset.ne_of_mem_erase hd
  exact (h.activity c d hd'.symm).sub (h.activity d c hd')

theorem JumpProcess.slice (h : JumpProcess T q μ X) {A : Set Ω} (hA : MeasurableSet A) (c : 𝒞)
    (r : ℝ) : ∫ ω in A, gInd q X c (r, ω) ∂μ = inflow q (pm μ X A) c r := by
  have hi : ∀ d, Integrable (fun ω => if X r ω = d then (1 : ℝ) else 0) (μ.restrict A) := by
    intro d
    have := (integrable_const (1 : ℝ) (μ := μ.restrict A)).indicator (h.meas r d)
    exact this
  have hv : ∀ d, ∫ ω in A, (if X r ω = d then (1 : ℝ) else 0) ∂μ = pm μ X A d r := by
    intro d
    have e : (fun ω => if X r ω = d then (1 : ℝ) else 0) =
        {ω | X r ω = d}.indicator fun _ => 1 := rfl
    rw [e, integral_indicator (h.meas r d), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply (h.meas r d), pm, inter_comm]
  unfold gInd inflow
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_sub ((hi d).const_mul _) ((hi c).const_mul _), integral_const_mul,
      integral_const_mul, hv, hv]
  · intro d _; exact ((hi d).const_mul _).sub ((hi c).const_mul _)

/-- **Master identity.** On an event of the realized past at `s`, the weights satisfy the forward
equation from time `s` on. -/
theorem JumpProcess.master (h : JumpProcess T q μ X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) {A : Set Ω} (hA : MeasurableSet[past X s] A) (c : 𝒞) :
    IntervalIntegrable (inflow q (pm μ X A) c) volume s t ∧
      ∫ r in s..t, inflow q (pm μ X A) c r = pm μ X A c t - pm μ X A c s := by
  have hA' : MeasurableSet A := h.past_le s _ hA
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
  have hint : Integrable (gInd q X c) ((volume.restrict (Ioc s t)).prod (μ.restrict A)) := by
    refine (h.gInd_int c).mono_measure ?_
    exact Measure.prod_mono (Measure.restrict_mono hsub le_rfl) Measure.restrict_le_self
  have hsl : (fun r => ∫ ω in A, gInd q X c (r, ω) ∂μ) = inflow q (pm μ X A) c :=
    funext fun r => h.slice hA' c r
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst, ← hsl]
    exact hint.integral_prod_left
  · have hm := h.mart (fun y => if y = c then 1 else 0) s t hs hst ht A hA
    have hL : ∫ ω in A, ((if X t ω = c then (1 : ℝ) else 0) - if X s ω = c then 1 else 0) ∂μ =
        pm μ X A c t - pm μ X A c s := by
      have hi : ∀ r, Integrable (fun ω => if X r ω = c then (1 : ℝ) else 0) (μ.restrict A) := by
        intro r
        have := (integrable_const (1 : ℝ) (μ := μ.restrict A)).indicator (h.meas r c)
        exact this
      have hv : ∀ r, ∫ ω in A, (if X r ω = c then (1 : ℝ) else 0) ∂μ = pm μ X A c r := by
        intro r
        have e : (fun ω => if X r ω = c then (1 : ℝ) else 0) =
            {ω | X r ω = c}.indicator fun _ => 1 := rfl
        rw [e, integral_indicator (h.meas r c), setIntegral_const, smul_eq_mul, mul_one,
          measureReal_restrict_apply (h.meas r c), pm, inter_comm]
      rw [integral_sub (hi t) (hi s), hv, hv]
    rw [← hL]
    refine Eq.trans ?_ hm.symm
    simp only [gen_ind]
    have hsw := integral_integral_swap (μ := volume.restrict (Ioc s t)) (ν := μ.restrict A)
      (f := fun r ω => gInd q X c (r, ω)) hint
    rw [intervalIntegral.integral_of_le hst, ← hsl, hsw]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show _ = ∫ r in s..t, _
    rw [intervalIntegral.integral_of_le hst]
    rfl

/-- The one-time law solves the forward equation. -/
theorem JumpProcess.forward (h : JumpProcess T q μ X) (hT : 0 ≤ T) :
    IsForward T q (pm μ X univ) := by
  refine forward_of_integral hT fun c => ⟨(h.master le_rfl hT le_rfl MeasurableSet.univ c).1, ?_⟩
  intro t ht
  rw [(h.master le_rfl ht.1 ht.2 MeasurableSet.univ c).2]; ring

theorem pm_univ (c : 𝒞) (t : ℝ) : pm μ X univ c t = μ.real {ω | X t ω = c} := by
  rw [pm, univ_inter]

/-! ### Markov property from forward uniqueness -/

theorem inflow_add (q : 𝒞 → 𝒞 → ℝ → ℝ) (ν ν' : 𝒞 → ℝ → ℝ) (l : ℝ) (c : 𝒞) (r : ℝ) :
    inflow q (fun c r => ν c r + l * ν' c r) c r = inflow q ν c r + l * inflow q ν' c r := by
  unfold inflow
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- If two events of the past have proportional laws of the present label, they have proportional
laws of every later label, with the same factor. -/
theorem JumpProcess.proportional (h : JumpProcess T q μ X) (hT : 0 ≤ T)
    (hu : ForwardUnique T q fun c => μ.real {ω | X 0 ω = c}) {t : ℝ} (ht : t ∈ Icc 0 T)
    {A B : Set Ω} (hA : MeasurableSet[past X t] A) (hB : MeasurableSet[past X t] B) (l : ℝ)
    (hAB : ∀ c, pm μ X A c t = l * pm μ X B c t) :
    ∀ r ∈ Icc t T, ∀ c, pm μ X A c r = l * pm μ X B c r := by
  -- perturb the one-time law after time `t`
  let g : 𝒞 → ℝ → ℝ := fun c r => pm μ X A c r - l * pm μ X B c r
  let ν : 𝒞 → ℝ → ℝ := fun c r => pm μ X univ c r + if r ≤ t then 0 else g c r
  have hg0 : ∀ c, g c t = 0 := fun c => by simp only [g]; rw [hAB c]; ring
  have hgi : ∀ c, ∀ r ∈ Icc t T, IntervalIntegrable (inflow q g c) volume t r ∧
      ∫ x in t..r, inflow q g c x = g c r := by
    intro c r hr
    have a1 := h.master ht.1 hr.1 hr.2 hA c
    have b1 := h.master ht.1 hr.1 hr.2 hB c
    have e : inflow q g c = fun x => inflow q (pm μ X A) c x + (-l) * inflow q (pm μ X B) c x := by
      funext x
      rw [← inflow_add]
      unfold inflow
      exact Finset.sum_congr rfl fun d _ => by simp only [g]; ring
    rw [e]
    refine ⟨a1.1.add (b1.1.const_mul _), ?_⟩
    rw [intervalIntegral.integral_add a1.1 (b1.1.const_mul _), intervalIntegral.integral_const_mul,
      a1.2, b1.2]
    have := hg0 c
    simp only [g] at this ⊢
    linarith
  have hin1 : ∀ c, ∀ x ≤ t, inflow q ν c x = inflow q (pm μ X univ) c x := by
    intro c x hx
    unfold inflow
    exact Finset.sum_congr rfl fun d _ => by simp only [ν, if_pos hx, add_zero]
  have hin2 : ∀ c, ∀ x, t < x → inflow q ν c x =
      inflow q (pm μ X univ) c x + inflow q g c x := by
    intro c x hx
    unfold inflow
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by simp only [ν, if_neg (not_le.2 hx)]; ring
  have hm := fun c => forward_integral hT (h.forward hT) c
  have hsub1 : ∀ c, IntervalIntegrable (inflow q (pm μ X univ) c) volume 0 t := fun c =>
    (hm c).1.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)
  have hsub2 : ∀ c, ∀ r ∈ Icc t T, IntervalIntegrable (inflow q (pm μ X univ) c) volume t r :=
    fun c r hr => (hm c).1.mono_set (by
      rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc ht.1 hr.2)
  have hi1 : ∀ c, ∀ r ∈ Icc 0 t, IntervalIntegrable (inflow q ν c) volume 0 r ∧
      ∫ x in (0:ℝ)..r, inflow q ν c x = ν c r - ν c 0 := by
    intro c r hr
    have e : ∀ x ∈ uIoc 0 r, inflow q (pm μ X univ) c x = inflow q ν c x := by
      intro x hx
      rw [uIoc_of_le hr.1] at hx
      exact (hin1 c x (hx.2.trans hr.2)).symm
    have hsub : IntervalIntegrable (inflow q (pm μ X univ) c) volume 0 r :=
      (hm c).1.mono_set (by
        rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl (hr.2.trans ht.2))
    refine ⟨hsub.congr e, ?_⟩
    rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall e),
      (hm c).2 0 r le_rfl hr.1 (hr.2.trans ht.2)]
    simp only [ν, if_pos hr.2, if_pos ht.1]; ring
  have hi2 : ∀ c, ∀ r ∈ Icc t T, IntervalIntegrable (inflow q ν c) volume t r ∧
      ∫ x in t..r, inflow q ν c x = pm μ X univ c r - pm μ X univ c t + g c r := by
    intro c r hr
    have e : ∀ x ∈ uIoc t r, inflow q (pm μ X univ) c x + inflow q g c x = inflow q ν c x := by
      intro x hx
      rw [uIoc_of_le hr.1] at hx
      exact (hin2 c x hx.1).symm
    refine ⟨((hsub2 c r hr).add (hgi c r hr).1).congr e, ?_⟩
    rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall e),
      intervalIntegral.integral_add (hsub2 c r hr) (hgi c r hr).1, (hgi c r hr).2,
      (hm c).2 t r ht.1 hr.1 hr.2]
  have hν : IsForward T q ν := by
    refine forward_of_integral hT fun c => ?_
    have h1 := hi1 c t ⟨ht.1, le_rfl⟩
    refine ⟨h1.1.trans (hi2 c T ⟨ht.2, le_rfl⟩).1, fun r hr => ?_⟩
    rcases le_total r t with hrt | hrt
    · rw [(hi1 c r ⟨hr.1, hrt⟩).2]; ring
    · have h2 := hi2 c r ⟨hrt, hr.2⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2]
      rcases hrt.eq_or_lt with rfl | hlt
      · simp only [ν, if_pos le_rfl, if_pos ht.1, hg0]; ring
      · simp only [ν, if_pos le_rfl, if_pos ht.1, if_neg (not_le.2 hlt)]; ring
  intro r hr c
  have h1 := hu ν (pm μ X univ) hν (h.forward hT)
    (fun c => by simp only [ν, if_pos ht.1, add_zero, pm_univ]) (fun c => pm_univ c 0) r
    ⟨ht.1.trans hr.1, hr.2⟩ c
  rcases hr.1.eq_or_lt with rfl | hlt
  · exact hAB c
  · simp only [ν, if_neg (not_le.2 hlt), g] at h1
    linarith

theorem pm_inter (A : Set Ω) (U : Set 𝒞) [DecidablePred (· ∈ U)] (c : 𝒞) (t : ℝ) :
    pm μ X (A ∩ {ω | X t ω ∈ U}) c t = if c ∈ U then pm μ X A c t else 0 := by
  unfold pm
  split_ifs with h
  · congr 1; ext ω
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      show X t ω ∈ U
      rw [show X t ω = c from h2]; exact h
  · have : A ∩ {ω | X t ω ∈ U} ∩ {ω | X t ω = c} = ∅ := by
      ext ω
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩
        exact h (by rw [← show X t ω = c from h2]; exact h1)
      · intro h; exact h.elim
    rw [this]; simp

/-- The same for finite-dimensional events of the future. -/
theorem JumpProcess.proportional_future (h : JumpProcess T q μ X) (hT : 0 ≤ T)
    (hu : ForwardUnique T q fun c => μ.real {ω | X 0 ω = c}) (B : ℝ → Set 𝒞) (I : Finset ℝ) :
    ∀ t ∈ Icc 0 T, (∀ r ∈ I, r ∈ Icc t T) → ∀ A A' : Set Ω, MeasurableSet[past X t] A →
      MeasurableSet[past X t] A' → ∀ l : ℝ, (∀ c, pm μ X A c t = l * pm μ X A' c t) →
      μ.real (A ∩ {ω | ∀ r ∈ I, X r ω ∈ B r}) = l * μ.real (A' ∩ {ω | ∀ r ∈ I, X r ω ∈ B r}) := by
  classical
  induction I using Finset.induction_on_min with
  | h0 =>
    intro t _ _ A A' hA hA' l hl
    have e : {ω | ∀ r ∈ (∅ : Finset ℝ), X r ω ∈ B r} = univ := by ext; simp
    rw [e, inter_univ, inter_univ, ← h.sum_pm_univ (h.past_le t _ hA) t,
      ← h.sum_pm_univ (h.past_le t _ hA') t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => hl c
  | step a s has ih =>
    intro t ht hI A A' hA hA' l hl
    have ha : a ∈ Icc t T := hI a (Finset.mem_insert_self _ _)
    have ha0 : a ∈ Icc 0 T := ⟨ht.1.trans ha.1, ha.2⟩
    have hp := h.proportional hT hu ht hA hA' l hl a ha
    have e : ∀ A : Set Ω, A ∩ {ω | ∀ r ∈ insert a s, X r ω ∈ B r} =
        (A ∩ {ω | X a ω ∈ B a}) ∩ {ω | ∀ r ∈ s, X r ω ∈ B r} := by
      intro A; ext ω
      simp only [mem_inter_iff, mem_setOf_eq, Finset.mem_insert, forall_eq_or_imp, and_assoc]
    rw [e, e]
    have hm := past_mem (X := X) (s := a) (r := a) ⟨ha0.1, le_rfl⟩ (B a)
    refine ih a ha0 (fun r hr => ⟨(has r hr).le, (hI r (Finset.mem_insert_of_mem hr)).2⟩) _ _
      ((past_mono ha.1 _ hA).inter hm) ((past_mono ha.1 _ hA').inter hm) l fun c => ?_
    rw [pm_inter, pm_inter, hp c]
    split_ifs <;> simp

/-- **Markov property** for finite-dimensional events. -/
theorem JumpProcess.markov (h : JumpProcess T q μ X) (hT : 0 ≤ T)
    (hu : ForwardUnique T q fun c => μ.real {ω | X 0 ω = c}) {t : ℝ} (ht : t ∈ Icc 0 T)
    {A : Set Ω} (hA : MeasurableSet[past X t] A) (d : 𝒞) (B : ℝ → Set 𝒞) (I : Finset ℝ)
    (hI : ∀ r ∈ I, r ∈ Icc t T) :
    μ.real (A ∩ {ω | X t ω = d} ∩ {ω | ∀ r ∈ I, X r ω ∈ B r}) * μ.real {ω | X t ω = d} =
      μ.real (A ∩ {ω | X t ω = d}) *
        μ.real ({ω | X t ω = d} ∩ {ω | ∀ r ∈ I, X r ω ∈ B r}) := by
  classical
  have hm : MeasurableSet[past X t] {ω | X t ω = d} :=
    past_mem (X := X) (s := t) (r := t) ⟨ht.1, le_rfl⟩ {d}
  rcases eq_or_ne (μ.real {ω | X t ω = d}) 0 with h0 | h0
  · have h1 : μ.real (A ∩ {ω | X t ω = d}) = 0 :=
      le_antisymm (h0 ▸ measureReal_mono inter_subset_right) measureReal_nonneg
    rw [h0, h1]; simp
  · have key := h.proportional_future hT hu B I t ht hI (A ∩ {ω | X t ω = d}) {ω | X t ω = d}
      (hA.inter hm) hm (μ.real (A ∩ {ω | X t ω = d}) / μ.real {ω | X t ω = d}) fun c => by
        by_cases hc : c = d
        · subst hc
          have e1 : pm μ X (A ∩ {ω | X t ω = c}) c t = μ.real (A ∩ {ω | X t ω = c}) := by
            rw [pm, inter_assoc, inter_self]
          have e2 : pm μ X {ω | X t ω = c} c t = μ.real {ω | X t ω = c} := by
            rw [pm, inter_self]
          rw [e1, e2, div_mul_cancel₀ _ h0]
        · have e1 : ∀ B : Set Ω, B ⊆ {ω | X t ω = d} → pm μ X B c t = 0 := by
            intro B hB
            have : B ∩ {ω | X t ω = c} = ∅ := by
              ext ω
              constructor
              · rintro ⟨h1, h2⟩
                exact hc ((show X t ω = c from h2).symm.trans (hB h1))
              · intro h; exact h.elim
            rw [pm, this]; simp
          rw [e1 _ inter_subset_right, e1 _ (subset_refl _), mul_zero]
    rw [key]; field_simp

end Process

end Nightfall.Realization
