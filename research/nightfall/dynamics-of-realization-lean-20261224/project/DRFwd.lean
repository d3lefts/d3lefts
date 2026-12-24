import DRProc

/-! # Lemma 5.3: forward equation with bounded rates, and uniqueness in law -/

open MeasureTheory Set Filter Topology

namespace Nightfall.Realization

/-! ### Existence by the Dyson series for a nonnegative bounded matrix -/

section Dyson
variable {𝒞 : Type} [Fintype 𝒞] (m : 𝒞 → 𝒞 → ℝ → ℝ) (B : ℝ) (ν₀ : 𝒞 → ℝ)

/-- The iterated integrals. -/
noncomputable def dy : ℕ → 𝒞 → ℝ → ℝ
  | 0, c, _ => ν₀ c
  | k + 1, c, t => ∫ s in (0:ℝ)..t, ∑ d, m c d s * dy k d s

variable {m B ν₀}

theorem bdd_intervalIntegrable {f : ℝ → ℝ} (hf : Measurable f) (h : ∀ t, 0 ≤ f t ∧ f t ≤ B)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := B)).mono_fun' hf.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    show ‖f t‖ ≤ B
    rw [Real.norm_of_nonneg (h t).1]; exact (h t).2

theorem dy_cont (hm : ∀ c d, Measurable (m c d) ∧ ∀ t, 0 ≤ m c d t ∧ m c d t ≤ B) :
    ∀ k c, Continuous (dy m ν₀ k c)
  | 0, _ => continuous_const
  | k + 1, c => by
    refine intervalIntegral.continuous_primitive (fun a b => ?_) 0
    have e : (fun x => ∑ d, m c d x * dy m ν₀ k d x) = ∑ d, fun x => m c d x * dy m ν₀ k d x := by
      ext x; simp only [Finset.sum_apply]
    rw [e]
    exact IntervalIntegrable.sum _ fun d _ =>
      (bdd_intervalIntegrable (hm c d).1 (hm c d).2 a b).mul_continuousOn
        (dy_cont hm k d).continuousOn

theorem dy_int (hm : ∀ c d, Measurable (m c d) ∧ ∀ t, 0 ≤ m c d t ∧ m c d t ≤ B) (k : ℕ) (c : 𝒞)
    (a b : ℝ) : IntervalIntegrable (fun s => ∑ d, m c d s * dy m ν₀ k d s) volume a b := by
  have := IntervalIntegrable.sum Finset.univ fun d _ =>
      (bdd_intervalIntegrable (hm c d).1 (hm c d).2 a b).mul_continuousOn
        (dy_cont (ν₀ := ν₀) hm k d).continuousOn
  refine this.congr fun s _ => ?_
  simp

theorem dy_bound (hB : 0 ≤ B) (hm : ∀ c d, Measurable (m c d) ∧ ∀ t, 0 ≤ m c d t ∧ m c d t ≤ B)
    (hν : ∀ c, 0 ≤ ν₀ c ∧ ν₀ c ≤ 1) : ∀ k c, ∀ t, 0 ≤ t →
      0 ≤ dy m ν₀ k c t ∧ dy m ν₀ k c t ≤ (Fintype.card 𝒞 * B * t) ^ k / k.factorial
  | 0, c, t, _ => by simpa [dy] using hν c
  | k + 1, c, t, ht => by
    have ih := dy_bound hB hm hν k
    have hp : ∀ s ∈ Icc 0 t, 0 ≤ ∑ d, m c d s * dy m ν₀ k d s ∧ ∑ d, m c d s * dy m ν₀ k d s ≤
        (Fintype.card 𝒞 * B) ^ (k + 1) * s ^ k / k.factorial := by
      intro s hs
      refine ⟨Finset.sum_nonneg fun d _ => mul_nonneg ((hm c d).2 s).1 (ih d s hs.1).1, ?_⟩
      calc ∑ d, m c d s * dy m ν₀ k d s
          ≤ ∑ _d : 𝒞, B * ((Fintype.card 𝒞 * B * s) ^ k / k.factorial) :=
            Finset.sum_le_sum fun d _ => mul_le_mul ((hm c d).2 s).2 (ih d s hs.1).2
              (ih d s hs.1).1 hB
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow (_ * B), pow_succ]; ring
    constructor
    · exact intervalIntegral.integral_nonneg ht fun s hs => (hp s hs).1
    · show ∫ s in (0:ℝ)..t, ∑ d, m c d s * dy m ν₀ k d s ≤ _
      have hmono := intervalIntegral.integral_mono_on ht (dy_int (ν₀ := ν₀) hm k c 0 t)
        (g := fun s => (Fintype.card 𝒞 * B) ^ (k + 1) * s ^ k / k.factorial)
        (by apply Continuous.intervalIntegrable; fun_prop) fun s hs => (hp s hs).2
      refine hmono.trans (le_of_eq ?_)
      have e : (fun s : ℝ => (Fintype.card 𝒞 * B) ^ (k + 1) * s ^ k / k.factorial) =
          fun s : ℝ => ((Fintype.card 𝒞 * B) ^ (k + 1) / k.factorial) * s ^ k := by
        funext s; ring
      rw [e, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
      have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
      have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      rw [zero_pow (Nat.succ_ne_zero k), sub_zero, mul_pow (_ * B)]
      field_simp

/-- A nonnegative solution of the integral equation. -/
theorem dyson {T : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hm : ∀ c d, Measurable (m c d) ∧ ∀ t, 0 ≤ m c d t ∧ m c d t ≤ B)
    (hν : ∀ c, 0 ≤ ν₀ c ∧ ν₀ c ≤ 1) : ∃ w : 𝒞 → ℝ → ℝ, (∀ c, w c 0 = ν₀ c) ∧
      (∀ c, ∀ t ∈ Icc 0 T, 0 ≤ w c t) ∧
      ∀ c, IntervalIntegrable (fun s => ∑ d, m c d s * w d s) volume 0 T ∧
        ∀ t ∈ Icc 0 T, w c t = w c 0 + ∫ s in (0:ℝ)..t, ∑ d, m c d s * w d s := by
  let C : ℝ := Fintype.card 𝒞 * B
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hB
  let u : ℕ → ℝ := fun k => (C * T) ^ k / k.factorial
  have hu : Summable u := Real.summable_pow_div_factorial _
  have hb : ∀ k c, ∀ t ∈ Icc 0 T, ‖dy m ν₀ k c t‖ ≤ u k := by
    intro k c t ht
    have h1 := dy_bound hB hm hν k c t ht.1
    rw [Real.norm_of_nonneg h1.1]
    refine h1.2.trans ?_
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hC ht.1)
      (mul_le_mul_of_nonneg_left ht.2 hC) k) (Nat.cast_nonneg _)
  let w : 𝒞 → ℝ → ℝ := fun c t => ∑' k, dy m ν₀ k c t
  have hs : ∀ c, ∀ t ∈ Icc 0 T, HasSum (fun k => dy m ν₀ k c t) (w c t) := fun c t ht =>
    (Summable.of_norm_bounded hu fun k => hb k c t ht).hasSum
  have hwc : ∀ c, ContinuousOn (w c) (Icc 0 T) := fun c =>
    continuousOn_tsum (fun k => (dy_cont hm k c).continuousOn) hu fun k t ht => hb k c t ht
  have hi : ∀ c, IntervalIntegrable (fun s => ∑ d, m c d s * w d s) volume 0 T := by
    intro c
    have := IntervalIntegrable.sum Finset.univ fun d _ =>
      (bdd_intervalIntegrable (hm c d).1 (hm c d).2 0 T).mul_continuousOn
        (g := w d) (by rw [uIcc_of_le hT]; exact hwc d)
    refine this.congr fun s _ => ?_
    simp
  have hint : ∀ c, ∀ t ∈ Icc 0 T, w c t = ν₀ c + ∫ s in (0:ℝ)..t, ∑ d, m c d s * w d s := by
    intro c t ht
    have hsub : uIoc 0 t ⊆ Icc 0 T := by
      rw [uIoc_of_le ht.1]; exact fun x hx => ⟨hx.1.le, hx.2.trans ht.2⟩
    have h1 : HasSum (fun k => ∫ s in (0:ℝ)..t, ∑ d, m c d s * dy m ν₀ k d s)
        (∫ s in (0:ℝ)..t, ∑ d, m c d s * w d s) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k _ => C * u k) ?_ ?_ ?_ ?_ ?_
      · intro k
        exact (Finset.measurable_sum _ fun d _ =>
          (hm c d).1.mul (dy_cont hm k d).measurable).aestronglyMeasurable
      · intro k
        refine Eventually.of_forall fun s hs => ?_
        refine (norm_sum_le _ _).trans ?_
        calc ∑ d, ‖m c d s * dy m ν₀ k d s‖ ≤ ∑ _d : 𝒞, B * u k := by
              refine Finset.sum_le_sum fun d _ => ?_
              rw [norm_mul, Real.norm_of_nonneg ((hm c d).2 s).1]
              exact mul_le_mul ((hm c d).2 s).2 (hb k d s (hsub hs)) (norm_nonneg _) hB
          _ = C * u k := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      · exact Eventually.of_forall fun _ _ => hu.mul_left _
      · exact intervalIntegrable_const
      · exact Eventually.of_forall fun s hs' => hasSum_sum fun d _ =>
          (hs d s (hsub hs')).mul_left _
    have h2 : HasSum (fun k => dy m ν₀ (k + 1) c t) (∫ s in (0:ℝ)..t, ∑ d, m c d s * w d s) := h1
    have h3 := (hs c t ht).summable.tsum_eq_zero_add
    show ∑' k, dy m ν₀ k c t = _
    rw [h3, h2.tsum_eq]; rfl
  have h0 : ∀ c, w c 0 = ν₀ c := by
    intro c
    rw [hint c 0 ⟨le_rfl, hT⟩, intervalIntegral.integral_same, add_zero]
  refine ⟨w, h0, fun c t ht => tsum_nonneg fun k => (dy_bound hB hm hν k c t ht.1).1, fun c =>
    ⟨hi c, fun t ht => ?_⟩⟩
  rw [h0]; exact hint c t ht

end Dyson

section Forward
variable {𝒞 : Type} [Fintype 𝒞] [DecidableEq 𝒞] {T K : ℝ} {q : 𝒞 → 𝒞 → ℝ → ℝ}

theorem sum_flow (a : 𝒞 → 𝒞 → ℝ) : ∑ c, ∑ d ∈ Finset.univ.erase c, (a c d - a d c) = 0 := by
  have h : ∀ c, ∑ d ∈ Finset.univ.erase c, (a c d - a d c) = ∑ d, (a c d - a d c) := fun c =>
    Finset.sum_erase _ (sub_self _)
  simp only [h, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_self]

theorem forward_sum (hT : 0 ≤ T) {ν : 𝒞 → ℝ → ℝ} (h : IsForward T q ν) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ∑ c, ν c t = ∑ c, ν c 0 := by
  have h1 := fun c => forward_integral hT h c
  have hsub : ∀ c, IntervalIntegrable (inflow q ν c) volume 0 t := fun c =>
    (h1 c).1.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)
  have h2 : ∑ c, ∫ r in (0:ℝ)..t, inflow q ν c r = 0 := by
    simp only [intervalIntegral.integral_of_le ht.1]
    rw [← (int_fsum Finset.univ fun c _ => (hsub c).1).2]
    have : ∀ r, ∑ c, inflow q ν c r = 0 := fun r => sum_flow fun c d => q c d r * ν d r
    simp only [this, integral_zero]
  have h3 : ∀ c, ∫ r in (0:ℝ)..t, inflow q ν c r = ν c t - ν c 0 := fun c =>
    (h1 c).2 0 t le_rfl ht.1 ht.2
  simp only [h3, Finset.sum_sub_distrib] at h2
  linarith

theorem forward_exists (hT : 0 < T)
    (hq : ∀ c d, c ≠ d → Measurable (q c d) ∧ ∀ t ∈ Icc 0 T, 0 ≤ q c d t ∧ q c d t ≤ K)
    {ν₀ : 𝒞 → ℝ} (h0 : ∀ c, 0 ≤ ν₀ c) (h1 : ∑ c, ν₀ c = 1) :
    ∃ ν, IsForward T q ν ∧ (∀ c, ν c 0 = ν₀ c) ∧
      ∀ t ∈ Icc 0 T, (∀ c, 0 ≤ ν c t) ∧ ∑ c, ν c t = 1 := by
  classical
  let D : ℝ := Fintype.card 𝒞
  let K' : ℝ := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  let L : ℝ := D * K'
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) hK'
  -- rates cut off outside the interval
  let q' : 𝒞 → 𝒞 → ℝ → ℝ := fun c d => if c = d then 0 else (Icc 0 T).indicator (q c d)
  have hq' : ∀ c d, Measurable (q' c d) ∧ ∀ t, 0 ≤ q' c d t ∧ q' c d t ≤ K' := by
    intro c d
    by_cases hcd : c = d
    · simp only [q', if_pos hcd]
      exact ⟨measurable_const, fun t => ⟨le_rfl, hK'⟩⟩
    · simp only [q', if_neg hcd]
      refine ⟨(hq c d hcd).1.indicator measurableSet_Icc, fun t => ?_⟩
      by_cases ht : t ∈ Icc 0 T
      · rw [indicator_of_mem ht]
        exact ⟨((hq c d hcd).2 t ht).1, ((hq c d hcd).2 t ht).2.trans (le_max_left _ _)⟩
      · rw [indicator_of_notMem ht]; exact ⟨le_rfl, hK'⟩
  let ex : 𝒞 → ℝ → ℝ := fun c t => ∑ d, q' d c t
  have hex : ∀ c t, 0 ≤ ex c t ∧ ex c t ≤ L := by
    intro c t
    refine ⟨Finset.sum_nonneg fun d _ => ((hq' d c).2 t).1, ?_⟩
    calc ∑ d, q' d c t ≤ ∑ _d : 𝒞, K' := Finset.sum_le_sum fun d _ => ((hq' d c).2 t).2
      _ = L := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let m : 𝒞 → 𝒞 → ℝ → ℝ := fun c d t => q' c d t + if c = d then L - ex c t else 0
  have hm : ∀ c d, Measurable (m c d) ∧ ∀ t, 0 ≤ m c d t ∧ m c d t ≤ K' + L := by
    intro c d
    constructor
    · refine (hq' c d).1.add ?_
      by_cases hcd : c = d
      · simp only [if_pos hcd]
        exact measurable_const.sub (Finset.measurable_sum _ fun e _ => (hq' e c).1)
      · simp only [if_neg hcd]; exact measurable_const
    · intro t
      have a1 := (hq' c d).2 t
      have a2 := hex c t
      simp only [m]
      split_ifs
      · constructor <;> linarith
      · constructor <;> linarith
  have hν : ∀ c, 0 ≤ ν₀ c ∧ ν₀ c ≤ 1 := fun c => ⟨h0 c, by
    rw [← h1]; exact Finset.single_le_sum (fun d _ => h0 d) (Finset.mem_univ c)⟩
  obtain ⟨w, w0, w1, w2⟩ := dyson hT.le (add_nonneg hK' hL) hm hν
  let e : ℝ → ℝ := fun t => Real.exp (-L * t)
  have hed : ∀ t, HasDerivAt e (-L * e t) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul (-L)).exp
    refine this.congr_deriv ?_
    simp only [e, id, mul_one]; ring
  have hec : Continuous e := by fun_prop
  have heac : AbsolutelyContinuousOnInterval e 0 T := by
    refine (ac_of_integral hT.le (g' := fun t => -L * e t)
      ((continuous_const.mul hec).intervalIntegrable _ _) fun t _ => ?_).1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hed x)
      ((continuous_const.mul hec).intervalIntegrable _ _)]
    ring
  let ν : 𝒞 → ℝ → ℝ := fun c t => e t * w c t
  have hF : IsForward T q ν := by
    intro c
    have hw := ac_of_integral hT.le (w2 c).1 (w2 c).2
    refine ⟨heac.fun_mul hw.1, ?_⟩
    filter_upwards [hw.2] with t ht hts
    refine ((hed t).mul (ht hts)).congr_deriv ?_
    have htI : t ∈ Icc 0 T := ⟨hts.1.le, hts.2.le⟩
    have hqe : ∀ c d, c ≠ d → q' c d t = q c d t := fun c d hcd => by
      simp only [q', if_neg hcd]; exact indicator_of_mem htI _
    have hq0 : ∀ c, q' c c t = 0 := fun c => by simp [q']
    have e1 : ∑ d, m c d t * w d t =
        ∑ d ∈ Finset.univ.erase c, q c d t * w d t + (L - ex c t) * w c t := by
      simp only [m, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      congr 1
      rw [← Finset.sum_erase (f := fun d => q' c d t * w d t) Finset.univ
        (show q' c c t * w c t = 0 by rw [hq0, zero_mul])]
      exact Finset.sum_congr rfl fun d hd => by rw [hqe c d (Finset.ne_of_mem_erase hd).symm]
    have e2 : ex c t = ∑ d ∈ Finset.univ.erase c, q d c t := by
      simp only [ex]
      rw [← Finset.sum_erase (f := fun d => q' d c t) Finset.univ (hq0 c)]
      exact Finset.sum_congr rfl fun d hd => hqe d c (Finset.ne_of_mem_erase hd)
    rw [e1, e2]
    unfold inflow
    simp only [ν, Finset.sum_sub_distrib]
    have e3 : ∑ d ∈ Finset.univ.erase c, q c d t * (e t * w d t) =
        e t * ∑ d ∈ Finset.univ.erase c, q c d t * w d t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
    rw [e3, ← Finset.sum_mul]
    ring
  have hν0 : ∀ c, ν c 0 = ν₀ c := fun c => by simp [ν, e, w0]
  refine ⟨ν, hF, hν0, fun t ht => ⟨fun c => mul_nonneg (Real.exp_nonneg _) (w1 c t ht), ?_⟩⟩
  rw [forward_sum hT.le hF ht]
  simp only [hν0, h1]

/-- Uniqueness for bounded rates, from any starting time. -/
theorem unique_bdd {s : ℝ}
    (hq : ∀ c d, c ≠ d → ∀ t ∈ Icc s T, 0 ≤ q c d t ∧ q c d t ≤ K) {ν ν' : 𝒞 → ℝ → ℝ}
    (h : ∀ c, ∀ t ∈ Icc s T, IntervalIntegrable (inflow q ν c) volume s t ∧
      ∫ r in s..t, inflow q ν c r = ν c t - ν c s)
    (h' : ∀ c, ∀ t ∈ Icc s T, IntervalIntegrable (inflow q ν' c) volume s t ∧
      ∫ r in s..t, inflow q ν' c r = ν' c t - ν' c s) (h0 : ∀ c, ν c s = ν' c s) :
    ∀ t ∈ Icc s T, ∀ c, ν c t = ν' c t := by
  intro t ht
  have hsT : s ≤ T := ht.1.trans ht.2
  let δ : 𝒞 → ℝ → ℝ := fun c r => ν c r - ν' c r
  have hδ : ∀ c, ∀ t ∈ Icc s T, IntervalIntegrable (inflow q δ c) volume s t ∧
      ∫ r in s..t, inflow q δ c r = δ c t := by
    intro c t ht
    have e : inflow q δ c = fun r => inflow q ν c r + (-1) * inflow q ν' c r := by
      funext r
      rw [← inflow_add]
      unfold inflow
      exact Finset.sum_congr rfl fun d _ => by simp only [δ]; ring
    rw [e]
    refine ⟨(h c t ht).1.add ((h' c t ht).1.const_mul _), ?_⟩
    rw [intervalIntegral.integral_add (h c t ht).1 ((h' c t ht).1.const_mul _),
      intervalIntegral.integral_const_mul, (h c t ht).2, (h' c t ht).2]
    simp only [δ, h0 c]; ring
  have hc : ∀ c, ContinuousOn (δ c) (Icc s T) := by
    intro c
    have h1 := intervalIntegral.continuousOn_primitive_interval' (hδ c T ⟨hsT, le_rfl⟩).1
      left_mem_uIcc
    rw [uIcc_of_le hsT] at h1
    exact h1.congr fun x hx => ((hδ c x hx).2).symm
  let D : ℝ := Fintype.card 𝒞
  let u : ℝ → ℝ := fun r => ∑ c, |δ c r|
  have huc : ContinuousOn u (Icc s T) := contOn_fsum _ fun c _ => (hc c).abs
  have hle : ∀ c r, |δ c r| ≤ u r := fun c r =>
    Finset.single_le_sum (f := fun c => |δ c r|) (fun d _ => abs_nonneg _) (Finset.mem_univ c)
  have hun : ∀ r, 0 ≤ u r := fun r => Finset.sum_nonneg fun c _ => abs_nonneg _
  have hin : ∀ c, ∀ r ∈ Icc s T, |inflow q δ c r| ≤ 2 * |K| * D * u r := by
    intro c r hr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ d ∈ Finset.univ.erase c, |q c d r * δ d r - q d c r * δ c r| ≤ 2 * |K| * u r := by
      intro d hd
      have hd' : d ≠ c := Finset.ne_of_mem_erase hd
      have a1 := hq c d hd'.symm r hr
      have a2 := hq d c hd' r hr
      have b1 : |q c d r * δ d r| ≤ |K| * u r := by
        rw [abs_mul, abs_of_nonneg a1.1]
        exact mul_le_mul (a1.2.trans (le_abs_self K)) (hle d r) (abs_nonneg _) (abs_nonneg _)
      have b2 : |q d c r * δ c r| ≤ |K| * u r := by
        rw [abs_mul, abs_of_nonneg a2.1]
        exact mul_le_mul (a2.2.trans (le_abs_self K)) (hle c r) (abs_nonneg _) (abs_nonneg _)
      refine (abs_sub _ _).trans ?_
      linarith
    calc ∑ d ∈ Finset.univ.erase c, |q c d r * δ d r - q d c r * δ c r|
        ≤ ∑ _d ∈ Finset.univ.erase c, 2 * |K| * u r := Finset.sum_le_sum hb
      _ ≤ ∑ _d : 𝒞, 2 * |K| * u r := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun _ _ _ => by have := hun r; positivity
      _ = 2 * |K| * D * u r := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hg : ∀ x ∈ Icc s T, u x ≤ D * (2 * |K| * D) * ∫ r in s..x, u r := by
    intro x hx
    have hux : IntervalIntegrable u volume s x := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hx.1]; exact huc.mono (Icc_subset_Icc le_rfl hx.2)
    have h1 : ∀ c, |δ c x| ≤ 2 * |K| * D * ∫ r in s..x, u r := by
      intro c
      rw [← (hδ c x hx).2, ← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
      exact intervalIntegral.integral_mono_on hx.1 (hδ c x hx).1.abs (hux.const_mul _)
        fun r hr => hin c r ⟨hr.1, hr.2.trans hx.2⟩
    calc u x ≤ ∑ _c : 𝒞, 2 * |K| * D * ∫ r in s..x, u r := Finset.sum_le_sum fun c _ => h1 c
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h1 := gronwall_zero huc (fun r _ => hun r) hg t ht
  intro c
  have h2 := hle c t
  rw [h1] at h2
  have h3 : δ c t = 0 := abs_nonpos_iff.1 h2
  exact sub_eq_zero.1 h3

theorem forward_unique_bdd (hT : 0 ≤ T)
    (hq : ∀ c d, c ≠ d → ∀ t ∈ Icc 0 T, 0 ≤ q c d t ∧ q c d t ≤ K) (ν₀ : 𝒞 → ℝ) :
    ForwardUnique T q ν₀ := by
  intro ν ν' h h' h0 h0'
  have aux : ∀ {ν : 𝒞 → ℝ → ℝ}, IsForward T q ν → ∀ c, ∀ t ∈ Icc 0 T,
      IntervalIntegrable (inflow q ν c) volume 0 t ∧
        ∫ r in (0:ℝ)..t, inflow q ν c r = ν c t - ν c 0 := by
    intro ν h c t ht
    have h1 := forward_integral hT h c
    exact ⟨h1.1.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2),
      h1.2 0 t le_rfl ht.1 ht.2⟩
  exact unique_bdd hq (aux h) (aux h') fun c => by rw [h0, h0']

/-- Uniqueness in law: equal laws of the present label on two events of the past give equal
probabilities of all finite-dimensional future events. -/
theorem law_unique {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {X : ℝ → Ω → 𝒞}
    {X' : ℝ → Ω' → 𝒞} (hq : ∀ c d, c ≠ d → ∀ t ∈ Icc 0 T, 0 ≤ q c d t ∧ q c d t ≤ K)
    (h : JumpProcess T q μ X) (h' : JumpProcess T q μ' X') (B : ℝ → Set 𝒞) (I : Finset ℝ) :
    ∀ t ∈ Icc 0 T, (∀ r ∈ I, r ∈ Icc t T) → ∀ (A : Set Ω) (A' : Set Ω'),
      MeasurableSet[past X t] A → MeasurableSet[past X' t] A' →
      (∀ c, pm μ X A c t = pm μ' X' A' c t) →
      μ.real (A ∩ {ω | ∀ r ∈ I, X r ω ∈ B r}) = μ'.real (A' ∩ {ω | ∀ r ∈ I, X' r ω ∈ B r}) := by
  classical
  refine Finset.induction_on_min I ?_ ?_
  · intro t _ _ A A' hA hA' hl
    have e : {ω | ∀ r ∈ (∅ : Finset ℝ), X r ω ∈ B r} = univ := by ext; simp
    have e' : {ω | ∀ r ∈ (∅ : Finset ℝ), X' r ω ∈ B r} = univ := by ext; simp
    rw [e, e', inter_univ, inter_univ, ← h.sum_pm_univ (h.past_le t _ hA) t,
      ← h'.sum_pm_univ (h'.past_le t _ hA') t]
    exact Finset.sum_congr rfl fun c _ => hl c
  · intro a s has ih t ht hI A A' hA hA' hl
    have ha : a ∈ Icc t T := hI a (Finset.mem_insert_self _ _)
    have ha0 : a ∈ Icc 0 T := ⟨ht.1.trans ha.1, ha.2⟩
    have hp := unique_bdd (s := t) (fun c d hcd r hr => hq c d hcd r ⟨ht.1.trans hr.1, hr.2⟩)
      (fun c r hr => h.master ht.1 hr.1 hr.2 hA c) (fun c r hr => h'.master ht.1 hr.1 hr.2 hA' c)
      hl a ha
    have e : ∀ A : Set Ω, A ∩ {ω | ∀ r ∈ insert a s, X r ω ∈ B r} =
        (A ∩ {ω | X a ω ∈ B a}) ∩ {ω | ∀ r ∈ s, X r ω ∈ B r} := by
      intro A; ext ω
      simp only [mem_inter_iff, mem_setOf_eq, Finset.mem_insert, forall_eq_or_imp, and_assoc]
    have e' : ∀ A : Set Ω', A ∩ {ω | ∀ r ∈ insert a s, X' r ω ∈ B r} =
        (A ∩ {ω | X' a ω ∈ B a}) ∩ {ω | ∀ r ∈ s, X' r ω ∈ B r} := by
      intro A; ext ω
      simp only [mem_inter_iff, mem_setOf_eq, Finset.mem_insert, forall_eq_or_imp, and_assoc]
    rw [e, e']
    refine ih a ha0 (fun r hr => ⟨(has r hr).le, (hI r (Finset.mem_insert_of_mem hr)).2⟩) _ _
      ((past_mono ha.1 _ hA).inter (past_mem (r := a) ⟨ha0.1, le_rfl⟩ (B a)))
      ((past_mono ha.1 _ hA').inter (past_mem (r := a) ⟨ha0.1, le_rfl⟩ (B a))) fun c => ?_
    rw [pm_inter, pm_inter, hp c]

end Forward

theorem proof_5_3 : claim_5_3 := by
  intro 𝒞 _ _ T K q hT hq ν₀ h0 h1
  have hq2 : ∀ c d, c ≠ d → ∀ t ∈ Icc 0 T, 0 ≤ q c d t ∧ q c d t ≤ K := fun c d hcd =>
    (hq c d hcd).2
  refine ⟨forward_exists hT hq h0 h1, forward_unique_bdd hT.le hq2 ν₀, ?_,
    fun hE => hE 𝒞 T K q ν₀ hT hq h0 h1⟩
  intro Ω Ω' _ _ μ μ' _ _ X X' hX hX' hi hi' I B hI
  have := law_unique hq2 hX hX' B I 0 ⟨le_rfl, hT.le⟩ hI univ univ MeasurableSet.univ
    MeasurableSet.univ fun c => by rw [pm_univ, pm_univ, hi, hi']
  simpa only [univ_inter] using this

end Nightfall.Realization
