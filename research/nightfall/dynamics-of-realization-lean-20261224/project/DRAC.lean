import Mathlib

/-! # Absolutely continuous functions: the facts used for the coherent dynamics -/

open MeasureTheory Set Filter Topology

namespace Nightfall.Realization

/-- Absolute continuity passes to any function whose increments are dominated. -/
theorem ac_of_dist_le {E F : Type} [PseudoMetricSpace E] [PseudoMetricSpace F] {f : ℝ → E}
    {g : ℝ → F} {a b K : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (g x) (g y) ≤ K * dist (f x) (f y)) :
    AbsolutelyContinuousOnInterval g a b := by
  unfold AbsolutelyContinuousOnInterval at hf ⊢
  have h1 := hf.const_mul K
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun E => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_
    h1
  refine Filter.mem_inf_of_right (Filter.mem_principal.2 ?_)
  rintro E ⟨hE, -⟩
  show ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2) ≤
    K * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => h _ (hE i hi).1 _ (hE i hi).2

theorem ac_congr {F : Type} [PseudoMetricSpace F] {f g : ℝ → F} {T : ℝ} (hT : 0 ≤ T)
    (hf : AbsolutelyContinuousOnInterval f 0 T) (h : ∀ x ∈ Icc 0 T, g x = f x) :
    AbsolutelyContinuousOnInterval g 0 T :=
  ac_of_dist_le (K := 1) hf fun x hx y hy => by
    rw [uIcc_of_le hT] at hx hy
    rw [h x hx, h y hy, one_mul]

theorem ae_Ioc_iff {P : ℝ → Prop} {s t T : ℝ} (hs : 0 ≤ s) (ht : t ≤ T)
    (h : ∀ᵐ x, x ∈ Ioo 0 T → P x) : ∀ᵐ x, x ∈ Ioc s t → P x := by
  have h0 : ∀ᵐ x : ℝ, x ≠ T := by
    rw [ae_iff]; simp
  filter_upwards [h, h0] with x hx hxT hxs
  exact hx ⟨hs.trans_lt hxs.1, lt_of_le_of_ne (hxs.2.trans ht) hxT⟩

/-- Fundamental theorem of calculus in the form used here. -/
theorem ac_integral {g g' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg : AbsolutelyContinuousOnInterval g 0 T)
    (hd : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt g (g' t) t) :
    IntervalIntegrable g' volume 0 T ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∫ r in s..t, g' r = g t - g s := by
  have e : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ᵐ x, x ∈ uIoc s t → deriv g x = g' x := by
    intro s t hs hst ht
    rw [uIoc_of_le hst]
    filter_upwards [ae_Ioc_iff hs ht hd] with x hx hxs
    exact (hx hxs).deriv
  constructor
  · refine hg.intervalIntegrable_deriv.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact e 0 T le_rfl hT le_rfl
  · intro s t hs hst ht
    rw [← intervalIntegral.integral_congr_ae (e s t hs hst ht)]
    refine (hg.mono ?_).integral_deriv_eq_sub
    rw [uIcc_of_le hT, uIcc_of_le hst]; exact Icc_subset_Icc hs ht

/-- An indefinite integral is absolutely continuous with the integrand as a.e. derivative. -/
theorem ac_of_integral {g g' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hi : IntervalIntegrable g' volume 0 T) (h : ∀ t ∈ Icc 0 T, g t = g 0 + ∫ r in (0:ℝ)..t, g' r) :
    AbsolutelyContinuousOnInterval g 0 T ∧
      ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt g (g' t) t := by
  constructor
  · have h1 := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0)
      (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
    refine ac_of_dist_le (K := 1) h1 fun x hx y hy => ?_
    rw [uIcc_of_le hT] at hx hy
    rw [h x hx, h y hy, one_mul, dist_add_left]
  · filter_upwards [hi.ae_hasDerivAt_integral] with t ht hts
    have h1 := ht (by rw [uIcc_of_le hT]; exact ⟨hts.1.le, hts.2.le⟩) 0
      (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
    have h2 := h1.const_add (g 0)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hts.1 hts.2] with s hs
    exact h s ⟨hs.1.le, hs.2.le⟩

/-- One-sided derivatives at every time when the integrand is continuous on the closed
interval. -/
theorem hasDerivWithin_of_integral {g g' : ℝ → ℝ} {a T : ℝ} (hT : a ≤ T)
    (hc : ContinuousOn g' (Icc a T)) (h : ∀ t ∈ Icc a T, g t = g a + ∫ r in a..t, g' r)
    {t : ℝ} (ht : t ∈ Icc a T) : HasDerivWithinAt g (g' t) (Icc a T) t := by
  let G : ℝ → ℝ := IccExtend hT ((Icc a T).restrict g')
  have hG : Continuous G := (continuousOn_iff_continuous_restrict.1 hc).Icc_extend'
  have hGe : ∀ x ∈ Icc a T, G x = g' x := fun x hx => IccExtend_of_mem hT _ hx
  have h1 : HasDerivAt (fun x => g a + ∫ r in a..x, G r) (G t) t :=
    ((hG.integral_hasStrictDerivAt a t).hasDerivAt).const_add (g a)
  rw [hGe t ht] at h1
  refine h1.hasDerivWithinAt.congr_of_mem ?_ ht
  intro x hx
  rw [h x hx]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hx.1] at hr
  exact (hGe r ⟨hr.1, hr.2.trans hx.2⟩).symm

/-- Gronwall in integral form with zero initial value. -/
theorem gronwall_zero {u : ℝ → ℝ} {s T K : ℝ} (hc : ContinuousOn u (Icc s T))
    (h0 : ∀ t ∈ Icc s T, 0 ≤ u t) (h : ∀ t ∈ Icc s T, u t ≤ K * ∫ r in s..t, u r) :
    ∀ t ∈ Icc s T, u t = 0 := by
  intro t ht
  have hsT : s ≤ T := ht.1.trans ht.2
  let G : ℝ → ℝ := IccExtend hsT ((Icc s T).restrict u)
  have hG : Continuous G := (continuousOn_iff_continuous_restrict.1 hc).Icc_extend'
  have hGe : ∀ x ∈ Icc s T, G x = u x := fun x hx => IccExtend_of_mem hsT _ hx
  let V : ℝ → ℝ := fun x => ∫ r in s..x, G r
  have hV : ∀ x, HasDerivAt V (G x) x := fun x => (hG.integral_hasStrictDerivAt s x).hasDerivAt
  have hVe : ∀ x ∈ Icc s T, V x = ∫ r in s..x, u r := by
    intro x hx
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hx.1] at hr
    exact hGe r ⟨hr.1, hr.2.trans hx.2⟩
  have hVn : ∀ x ∈ Icc s T, 0 ≤ V x := by
    intro x hx
    rw [hVe x hx]
    exact intervalIntegral.integral_nonneg hx.1 fun r hr => h0 r ⟨hr.1, hr.2.trans hx.2⟩
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le (f := V) (f' := G) (δ := 0) (K := K)
    (ε := 0) (a := s) (b := T) (fun x _ => (hV x).continuousAt.continuousWithinAt)
    (fun x _ => (hV x).hasDerivWithinAt) (by simp [V]) (by
      intro x hx
      have hx' : x ∈ Icc s T := ⟨hx.1, hx.2.le⟩
      rw [hGe x hx', Real.norm_of_nonneg (h0 x hx'), Real.norm_of_nonneg (hVn x hx'), hVe x hx',
        add_zero]
      exact h x hx') t ht
  rw [gronwallBound_ε0, zero_mul] at hb
  have h1 : V t = 0 := norm_le_zero_iff.1 hb
  have h2 := h t ht
  rw [← hVe t ht, h1, mul_zero] at h2
  exact le_antisymm h2 (h0 t ht)

/-! ### Finite sums -/

theorem int_fsum {ι α : Type} [MeasurableSpace α] {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (h : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x => ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h2 := h a (Finset.mem_insert_self _ _)
    simp only [Finset.sum_insert ha]
    exact ⟨h2.add h1.1, by rw [integral_add h2 h1.1, h1.2]⟩

theorem contOn_fsum {ι α : Type} [TopologicalSpace α] (s : Finset ι) {f : ι → α → ℝ} {U : Set α}
    (h : ∀ i ∈ s, ContinuousOn (f i) U) : ContinuousOn (fun x => ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ind_eq {α β : Type} [DecidableEq β] (g : α → β) (d : β) :
    (fun ω => if g ω = d then (1 : ℝ) else 0) = {ω | g ω = d}.indicator fun _ => 1 := by
  funext ω
  by_cases h : g ω = d <;> simp [h]

end Nightfall.Realization
