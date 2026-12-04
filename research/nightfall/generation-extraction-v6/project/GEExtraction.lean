import GEInfoTree

/-! Theorem 7.2(c) (`thm:onepot`): the extraction requirement.

For a finite latent `Θ` with law `w`, outputs `X` with rows `Q θ` (any joint law; no conditional
independence is used), every deterministic statistic `Y = c(X)` (for instance the transcript `H_q`
of a tree), every `u : supp Θ → [0,1]` and every `Y`-measurable estimate `T`,
`E (u(Θ) − T)² ≥ Var u(Θ) − ½ I(Θ; Y)` in nats, where `I(Θ; Y)` is
`generatorInfo w (observationRows c Q)`.

The proof follows the manuscript:
* the conditional mean minimises the quadratic loss (`quad_min`);
* the law of total variance;
* Pinsker's inequality with the sharp constant: `2 (E_p u − E_q u)² ≤ KL(p‖q)` for
  `[0,1]`-valued `u`. This is proved from binary Pinsker (`binary_pinsker`, by monotonicity of the
  defect in `b`) and a log-sum reduction (`log_sum_le`, from Gibbs' inequality). -/
namespace Nightfall.GEv6.Extraction
open Finset Real

/-! ### Binary Pinsker -/

/-- Binary relative entropy `kl(a ‖ b)` in nats, written without division. -/
noncomputable def klBin (a b : ℝ) : ℝ :=
  a * Real.log a - a * Real.log b + (1 - a) * Real.log (1 - a) - (1 - a) * Real.log (1 - b)

/-- The `b`-dependent part of `kl(a ‖ b) − 2 (a − b)²`. -/
noncomputable def pinskerG (a b : ℝ) : ℝ :=
  -(a * Real.log b) - (1 - a) * Real.log (1 - b) - 2 * (a - b) ^ 2

theorem klBin_sub (a b : ℝ) :
    klBin a b - 2 * (a - b) ^ 2 =
      a * Real.log a + (1 - a) * Real.log (1 - a) + pinskerG a b := by
  unfold klBin pinskerG
  ring

theorem pinskerG_self (a : ℝ) :
    a * Real.log a + (1 - a) * Real.log (1 - a) + pinskerG a a = 0 := by
  unfold pinskerG
  ring

theorem pinskerG_hasDerivAt (a : ℝ) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (pinskerG a) ((b - a) * (1 - 2 * b) ^ 2 / (b * (1 - b))) b := by
  have hb0' : b ≠ 0 := hb0.ne'
  have hb1' : 1 - b ≠ 0 := (sub_pos.mpr hb1).ne'
  have h1 : HasDerivAt (fun y => Real.log y) (1 / b) b := (hasDerivAt_id' b).log hb0'
  have h2 : HasDerivAt (fun y => Real.log (1 - y)) (-1 / (1 - b)) b :=
    ((hasDerivAt_id' b).const_sub 1).log hb1'
  have h3 : HasDerivAt (fun y => (a - y) ^ 2) (2 * (a - b) * (-1)) b := by
    have h := ((hasDerivAt_id' b).const_sub a).pow 2
    convert h using 1
    norm_num <;> ring
  have h := ((h1.const_mul a).neg.sub (h2.const_mul (1 - a))).sub (h3.const_mul 2)
  have hfun : (((-fun y => a * Real.log y) - fun y => (1 - a) * Real.log (1 - y)) -
      fun y => 2 * (a - y) ^ 2) = pinskerG a := by
    funext y
    simp only [Pi.sub_apply, Pi.neg_apply, pinskerG]
  rw [hfun] at h
  convert h using 1
  field_simp
  ring

theorem pinskerG_continuousOn (a : ℝ) (S : Set ℝ) (h0 : a = 0 ∨ ∀ b ∈ S, b ≠ 0)
    (h1 : a = 1 ∨ ∀ b ∈ S, 1 - b ≠ 0) : ContinuousOn (pinskerG a) S := by
  have c1 : ContinuousOn (fun b => a * Real.log b) S := by
    rcases h0 with ha | hS
    · subst ha
      simp only [zero_mul]
      exact continuousOn_const
    · exact continuousOn_const.mul (Real.continuousOn_log.mono fun b hb => hS b hb)
  have c2 : ContinuousOn (fun b => (1 - a) * Real.log (1 - b)) S := by
    rcases h1 with ha | hS
    · subst ha
      simp only [sub_self, zero_mul]
      exact continuousOn_const
    · exact continuousOn_const.mul (Real.continuousOn_log.comp
        (continuousOn_const.sub continuousOn_id) fun b hb => hS b hb)
  have c3 : ContinuousOn (fun b => 2 * (a - b) ^ 2) S :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)
  exact (c1.neg.sub c2).sub c3

/-- **Binary Pinsker inequality**, sharp constant: `2 (a − b)² ≤ kl(a ‖ b)`. -/
theorem binary_pinsker {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ klBin a b := by
  have hle : pinskerG a a ≤ pinskerG a b := by
    rcases le_or_gt a b with hab | hba
    · have ha1' : a < 1 := lt_of_le_of_lt hab hb1
      have hmono : MonotoneOn (pinskerG a) (Set.Ico a 1) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico a 1)
          (f' := fun x => (x - a) * (1 - 2 * x) ^ 2 / (x * (1 - x)))
        · apply pinskerG_continuousOn
          · rcases ha0.eq_or_lt with h | h
            · exact Or.inl h.symm
            · exact Or.inr fun x hx => (lt_of_lt_of_le h hx.1).ne'
          · exact Or.inr fun x hx => (sub_pos.mpr hx.2).ne'
        · intro x hx
          rw [interior_Ico] at hx
          exact (pinskerG_hasDerivAt a (lt_of_le_of_lt ha0 hx.1) hx.2).hasDerivWithinAt
        · intro x hx
          rw [interior_Ico] at hx
          have hx0 : 0 < x := lt_of_le_of_lt ha0 hx.1
          exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1.le) (sq_nonneg _))
            (mul_pos hx0 (sub_pos.mpr hx.2)).le
      exact hmono ⟨le_rfl, ha1'⟩ ⟨hab, hb1⟩ hab
    · have ha0' : 0 < a := lt_trans hb0 hba
      have hanti : AntitoneOn (pinskerG a) (Set.Ioc 0 a) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 a)
          (f' := fun x => (x - a) * (1 - 2 * x) ^ 2 / (x * (1 - x)))
        · apply pinskerG_continuousOn
          · exact Or.inr fun x hx => hx.1.ne'
          · rcases ha1.eq_or_lt with h | h
            · exact Or.inl h
            · exact Or.inr fun x hx => (sub_pos.mpr (lt_of_le_of_lt hx.2 h)).ne'
        · intro x hx
          rw [interior_Ioc] at hx
          exact (pinskerG_hasDerivAt a hx.1 (lt_of_lt_of_le hx.2 ha1)).hasDerivWithinAt
        · intro x hx
          rw [interior_Ioc] at hx
          have hx1 : x < 1 := lt_of_lt_of_le hx.2 ha1
          show (x - a) * (1 - 2 * x) ^ 2 / (x * (1 - x)) ≤ 0
          have hneg : (x - a) * (1 - 2 * x) ^ 2 / (x * (1 - x)) =
              -((a - x) * (1 - 2 * x) ^ 2 / (x * (1 - x))) := by ring
          rw [hneg, neg_nonpos]
          exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.2.le) (sq_nonneg _))
            (mul_pos hx.1 (sub_pos.mpr hx1)).le
      exact hanti ⟨hb0, hba.le⟩ ⟨ha0', le_rfl⟩ hba.le
  have h := klBin_sub a b
  have h' := pinskerG_self a
  linarith

/-! ### Gibbs and log-sum -/

theorem gibbs_term {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y = 0 → x = 0) :
    x - y ≤ x * (Real.log x - Real.log y) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simp only [zero_sub, zero_mul, neg_nonpos]
    exact hy
  · have hy' : 0 < y := lt_of_le_of_ne hy (fun h0 => (ne_of_gt h) (hxy h0.symm))
    have hl := Real.log_le_sub_one_of_pos (div_pos hy' h)
    rw [Real.log_div hy'.ne' h.ne'] at hl
    have hx0 : x ≠ 0 := h.ne'
    have key : x * (Real.log y - Real.log x) ≤ y - x :=
      calc x * (Real.log y - Real.log x) ≤ x * (y / x - 1) :=
            mul_le_mul_of_nonneg_left hl h.le
        _ = y - x := by field_simp
    rw [mul_sub] at key ⊢
    linarith

variable {T : Type} [Fintype T]

/-- **Log-sum inequality** (no division). -/
theorem log_sum_le (x y : T → ℝ) (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t)
    (hxy : ∀ t, y t = 0 → x t = 0) :
    (∑ t, x t) * (Real.log (∑ t, x t) - Real.log (∑ t, y t)) ≤
      ∑ t, x t * (Real.log (x t) - Real.log (y t)) := by
  rcases (Finset.sum_nonneg fun t _ => hx t : 0 ≤ ∑ t, x t).eq_or_lt with hX | hX
  · have hx0 : ∀ t, x t = 0 := fun t =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hx t)).mp hX.symm t (mem_univ t)
    rw [← hX, zero_mul]
    simp [hx0]
  · have hY : 0 < ∑ t, y t := by
      rcases (Finset.sum_nonneg fun t _ => hy t : 0 ≤ ∑ t, y t).eq_or_lt with hY | hY
      · have hy0 : ∀ t, y t = 0 := fun t =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hy t)).mp hY.symm t (mem_univ t)
        have : ∑ t, x t = 0 := Finset.sum_eq_zero fun t _ => hxy t (hy0 t)
        linarith
      · exact hY
    set X := ∑ t, x t with hXdef
    set Y := ∑ t, y t with hYdef
    have hg : ∀ t, x t - y t * X / Y ≤ x t * (Real.log (x t) - Real.log (y t * X / Y)) := by
      intro t
      refine gibbs_term (hx t) (div_nonneg (mul_nonneg (hy t) hX.le) hY.le) (fun h => ?_)
      have hyt : y t = 0 := by
        by_contra hne
        have : 0 < y t * X / Y := div_pos (mul_pos (lt_of_le_of_ne (hy t) (Ne.symm hne)) hX) hY
        linarith
      exact hxy t hyt
    have hterm : ∀ t, x t * (Real.log (x t) - Real.log (y t * X / Y)) =
        x t * (Real.log (x t) - Real.log (y t)) - x t * (Real.log X - Real.log Y) := by
      intro t
      rcases (hx t).eq_or_lt with h0 | hpos
      · rw [← h0]
        ring
      · have hyt : 0 < y t := lt_of_le_of_ne (hy t) (fun h => (ne_of_gt hpos) (hxy t h.symm))
        rw [Real.log_div (mul_pos hyt hX).ne' hY.ne', Real.log_mul hyt.ne' hX.ne']
        ring
    have hY0 : Y ≠ 0 := hY.ne'
    have hsum : ∑ t, (x t - y t * X / Y) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← hYdef, ← hXdef]
      have hc : Y * X / Y = X := by field_simp
      rw [hc, sub_self]
    have hle := Finset.sum_le_sum fun t (_ : t ∈ univ) => hg t
    rw [hsum] at hle
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul] at hle
    rw [← hXdef] at hle
    linarith

/-- Relative entropy `KL(p ‖ q)` in nats (no division). -/
noncomputable def klDiv (p q : T → ℝ) : ℝ := ∑ t, p t * (Real.log (p t) - Real.log (q t))

/-- **Pinsker for `[0,1]`-valued functions**, sharp constant. -/
theorem pinsker_bounded (p q u : T → ℝ) (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 ≤ q t)
    (hp1 : ∑ t, p t = 1) (hq1 : ∑ t, q t = 1) (hpq : ∀ t, q t = 0 → p t = 0)
    (hu0 : ∀ t, 0 ≤ u t) (hu1 : ∀ t, u t ≤ 1) :
    2 * (∑ t, p t * u t - ∑ t, q t * u t) ^ 2 ≤ klDiv p q := by
  have hkl0 : 0 ≤ klDiv p q := by
    have h := Finset.sum_le_sum fun t (_ : t ∈ univ) => gibbs_term (hp t) (hq t) (hpq t)
    rw [Finset.sum_sub_distrib, hp1, hq1, sub_self] at h
    exact h
  set a := ∑ t, p t * u t with ha
  set b := ∑ t, q t * u t with hb
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun t _ => mul_nonneg (hp t) (hu0 t)
  have ha1 : a ≤ 1 := by
    rw [← hp1]
    exact Finset.sum_le_sum fun t _ => mul_le_of_le_one_right (hp t) (hu1 t)
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun t _ => mul_nonneg (hq t) (hu0 t)
  have hb1 : b ≤ 1 := by
    rw [← hq1]
    exact Finset.sum_le_sum fun t _ => mul_le_of_le_one_right (hq t) (hu1 t)
  -- Degenerate prior means: `u` is constant on the support of `q`, hence of `p`.
  rcases hb0.eq_or_lt with hb0' | hbpos
  · have hz : ∀ t, p t * u t = 0 := by
      intro t
      have hqt : q t * u t = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => mul_nonneg (hq t) (hu0 t))).mp
          hb0'.symm t (mem_univ t)
      rcases mul_eq_zero.mp hqt with h | h
      · rw [hpq t h, zero_mul]
      · rw [h, mul_zero]
    have ha' : a = 0 := Finset.sum_eq_zero fun t _ => hz t
    rw [ha', ← hb0']
    simpa using hkl0
  rcases hb1.eq_or_lt with hb1' | hblt
  · have hz : ∀ t, p t * (1 - u t) = 0 := by
      intro t
      have hsum : ∑ t, q t * (1 - u t) = 0 := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hq1]
        rw [← hb, hb1', sub_self]
      have hqt : q t * (1 - u t) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun t _ => mul_nonneg (hq t) (sub_nonneg.mpr (hu1 t)))).mp hsum t (mem_univ t)
      rcases mul_eq_zero.mp hqt with h | h
      · rw [hpq t h, zero_mul]
      · rw [h, mul_zero]
    have ha' : a = 1 := by
      have : ∑ t, p t * (1 - u t) = 0 := Finset.sum_eq_zero fun t _ => hz t
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp1] at this
      rw [ha]
      linarith
    rw [ha', hb1']
    simpa using hkl0
  -- Log-sum on `u` and on `1 − u`.
  have hterm : ∀ (v : T → ℝ), (∀ t, 0 ≤ v t) → ∀ t,
      p t * v t * (Real.log (p t * v t) - Real.log (q t * v t)) =
        p t * v t * (Real.log (p t) - Real.log (q t)) := by
    intro v hv t
    rcases (mul_nonneg (hp t) (hv t)).eq_or_lt with h0 | hpos
    · rw [← h0]
      ring
    · have hvt : 0 < v t := by
        rcases (hv t).eq_or_lt with h | h
        · rw [← h, mul_zero] at hpos
          exact absurd hpos (lt_irrefl 0)
        · exact h
      have hpt' : 0 < p t := by
        rcases (hp t).eq_or_lt with h | h
        · rw [← h, zero_mul] at hpos
          exact absurd hpos (lt_irrefl 0)
        · exact h
      have hqt : 0 < q t := lt_of_le_of_ne (hq t) (fun h => (ne_of_gt hpt') (hpq t h.symm))
      rw [Real.log_mul hpt'.ne' hvt.ne', Real.log_mul hqt.ne' hvt.ne']
      ring
  have hcond : ∀ (v : T → ℝ), (∀ t, 0 ≤ v t) → ∀ t, q t * v t = 0 → p t * v t = 0 := by
    intro v hv t h
    rcases mul_eq_zero.mp h with h | h
    · rw [hpq t h, zero_mul]
    · rw [h, mul_zero]
  have hu1' : ∀ t, 0 ≤ 1 - u t := fun t => sub_nonneg.mpr (hu1 t)
  have L1 := log_sum_le (fun t => p t * u t) (fun t => q t * u t)
    (fun t => mul_nonneg (hp t) (hu0 t)) (fun t => mul_nonneg (hq t) (hu0 t)) (hcond u hu0)
  have L2 := log_sum_le (fun t => p t * (1 - u t)) (fun t => q t * (1 - u t))
    (fun t => mul_nonneg (hp t) (hu1' t)) (fun t => mul_nonneg (hq t) (hu1' t))
    (hcond (fun t => 1 - u t) hu1')
  have hterm1 : ∀ t, p t * u t * (Real.log (p t * u t) - Real.log (q t * u t)) =
      p t * u t * (Real.log (p t) - Real.log (q t)) := fun t => hterm u hu0 t
  have hterm2 : ∀ t, p t * (1 - u t) * (Real.log (p t * (1 - u t)) - Real.log (q t * (1 - u t))) =
      p t * (1 - u t) * (Real.log (p t) - Real.log (q t)) := fun t => hterm _ hu1' t
  simp only [hterm1] at L1
  simp only [hterm2] at L2
  rw [← ha, ← hb] at L1
  have hs1 : ∑ t, p t * (1 - u t) = 1 - a := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp1, ha]
  have hs2 : ∑ t, q t * (1 - u t) = 1 - b := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hq1, hb]
  rw [hs1, hs2] at L2
  have hsplit : klDiv p q = ∑ t, p t * u t * (Real.log (p t) - Real.log (q t)) +
      ∑ t, p t * (1 - u t) * (Real.log (p t) - Real.log (q t)) := by
    unfold klDiv
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hbin := binary_pinsker ha0 ha1 hbpos hblt
  unfold klBin at hbin
  rw [hsplit]
  linarith [L1, L2, hbin]

/-! ### The extraction requirement -/

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]

theorem sum_sliceMass_mul (c : X → Y) (q : X → ℝ) (g : Y → ℝ) :
    ∑ y, sliceMass c q y * g y = ∑ x, q x * g (c x) := by
  unfold sliceMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (c x)]
  · simp
  · intro y _ hy
    rw [if_neg (fun h => hy h.symm), zero_mul]
  · simp

/-- The conditional mean minimises the quadratic loss. Division by a zero mass is harmless. -/
theorem quad_min (pr u : T → ℝ) (hpr : ∀ t, 0 ≤ pr t) (e : ℝ) :
    ∑ t, pr t * u t ^ 2 - (∑ t, pr t * u t) ^ 2 / ∑ t, pr t ≤ ∑ t, pr t * (u t - e) ^ 2 := by
  have hexp : ∑ t, pr t * (u t - e) ^ 2 =
      ∑ t, pr t * u t ^ 2 - 2 * e * (∑ t, pr t * u t) + e ^ 2 * ∑ t, pr t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hexp]
  rcases (Finset.sum_nonneg fun t _ => hpr t : 0 ≤ ∑ t, pr t).eq_or_lt with hm | hm
  · have hz : ∀ t, pr t = 0 := fun t =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hpr t)).mp hm.symm t (mem_univ t)
    simp [hz]
  · have hsq : 0 ≤ (e * ∑ t, pr t - ∑ t, pr t * u t) ^ 2 / ∑ t, pr t :=
      div_nonneg (sq_nonneg _) hm.le
    have hid : (e * ∑ t, pr t - ∑ t, pr t * u t) ^ 2 / ∑ t, pr t =
        e ^ 2 * ∑ t, pr t - 2 * e * (∑ t, pr t * u t) +
          (∑ t, pr t * u t) ^ 2 / ∑ t, pr t := by
      have hm0 : ∑ t, pr t ≠ 0 := hm.ne'
      field_simp
      ring
    linarith

/-- Mass-weighted information of `Θ` about the cell `y`: `Pr(y) · KL(P_{Θ|y} ‖ P_Θ)`. -/
noncomputable def cellInfo (w : T → ℝ) (R : T → Y → ℝ) (y : Y) : ℝ :=
  ∑ t, w t * R t y *
    (Real.log (w t * R t y) - Real.log (∑ s, w s * R s y) - Real.log (w t))

theorem generatorInfo_eq_sum_cellInfo (w : T → ℝ) (R : T → Y → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hR : ∀ t y, 0 ≤ R t y) :
    generatorInfo w R = ∑ y, cellInfo w R y := by
  have hterm : ∀ t y, w t * R t y *
      (Real.log (w t * R t y) - Real.log (∑ s, w s * R s y) - Real.log (w t)) =
        w t * (R t y * Real.log (R t y)) - w t * R t y * Real.log (∑ s, w s * R s y) := by
    intro t y
    rcases (hw t).eq_or_lt with h | h
    · rw [← h]
      ring
    · rcases (hR t y).eq_or_lt with h' | h'
      · rw [← h']
        ring
      · rw [Real.log_mul h.ne' h'.ne']
        ring
  have h1 : ∑ y, ∑ t, w t * R t y *
      (Real.log (w t * R t y) - Real.log (∑ s, w s * R s y) - Real.log (w t)) =
        ∑ t, w t * ∑ y, R t y * Real.log (R t y) -
          ∑ y, (∑ s, w s * R s y) * Real.log (∑ s, w s * R s y) := by
    simp only [hterm, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun y t => w t * (R t y * Real.log (R t y)))]
    congr 1
    · exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
    · exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
  unfold cellInfo generatorInfo entropy mixture
  rw [h1]
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib, mul_neg]
  ring

/-- Per cell: `Pr(y) (E[u|y] − E u)² ≤ ½ · Pr(y) KL(P_{Θ|y} ‖ P_Θ)`, written without division. -/
theorem cell_pinsker (w : T → ℝ) (R : T → Y → ℝ) (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hR : ∀ t y, 0 ≤ R t y) (u : T → ℝ) (hu0 : ∀ t, 0 ≤ u t) (hu1 : ∀ t, u t ≤ 1) (y : Y) :
    (∑ t, w t * R t y * u t) ^ 2 / (∑ t, w t * R t y) ≤
      2 * (∑ t, w t * u t) * (∑ t, w t * R t y * u t) -
        (∑ t, w t * u t) ^ 2 * (∑ t, w t * R t y) + cellInfo w R y / 2 := by
  set m := ∑ t, w t * R t y with hm
  set S := ∑ t, w t * R t y * u t with hS
  set ub := ∑ t, w t * u t with hub
  have hpr : ∀ t, 0 ≤ w t * R t y := fun t => mul_nonneg (hw t) (hR t y)
  rcases (Finset.sum_nonneg fun t _ => hpr t : 0 ≤ m).eq_or_lt with hm0 | hmpos
  · have hz : ∀ t, w t * R t y = 0 := fun t =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hpr t)).mp hm0.symm t (mem_univ t)
    have hS0 : S = 0 := by
      rw [hS]
      exact Finset.sum_eq_zero fun t _ => by rw [hz t, zero_mul]
    have hc0 : cellInfo w R y = 0 := by
      unfold cellInfo
      exact Finset.sum_eq_zero fun t _ => by rw [hz t, zero_mul]
    have hm00 : m = 0 := by
      rw [hm]
      exact hm0.symm
    rw [hS0, hm00, hc0]
    simp
  · let p : T → ℝ := fun t => w t * R t y / m
    have hp0 : ∀ t, 0 ≤ p t := fun t => div_nonneg (hpr t) hmpos.le
    have hp1 : ∑ t, p t = 1 := by
      show ∑ t, w t * R t y / m = 1
      rw [← Finset.sum_div, ← hm]
      exact div_self hmpos.ne'
    have hpw : ∀ t, w t = 0 → p t = 0 := fun t h => by
      show w t * R t y / m = 0
      rw [h, zero_mul, zero_div]
    have hP := pinsker_bounded p w u hp0 hw hp1 hw1 hpw hu0 hu1
    have hpu : ∑ t, p t * u t = S / m := by
      show ∑ t, w t * R t y / m * u t = S / m
      rw [hS, Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ => by ring
    have hkl : m * klDiv p w = cellInfo w R y := by
      unfold klDiv cellInfo
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      show m * (w t * R t y / m * (Real.log (w t * R t y / m) - Real.log (w t))) = _
      rcases (hpr t).eq_or_lt with h0 | hpos
      · rw [← h0]
        simp
      · have hm0 : m ≠ 0 := hmpos.ne'
        rw [Real.log_div hpos.ne' hm0, ← hm]
        field_simp
    rw [hpu] at hP
    have hmul : m * (2 * (S / m - ub) ^ 2) ≤ m * klDiv p w :=
      mul_le_mul_of_nonneg_left hP hmpos.le
    rw [hkl] at hmul
    have hexp : m * (2 * (S / m - ub) ^ 2) = 2 * (S ^ 2 / m - 2 * ub * S + ub ^ 2 * m) := by
      have hm0 : m ≠ 0 := hmpos.ne'
      field_simp
      ring
    rw [hexp] at hmul
    linarith

/-- **Theorem 7.2(c), extraction requirement.** For every deterministic statistic `c` of the
output (for instance the transcript of a tree), every `u : T → [0,1]` and every estimate
`est` measurable with respect to the statistic:
`E (u(Θ) − est)² ≥ Var u(Θ) − ½ I(Θ; c(X))`. -/
theorem extraction_requirement (c : X → Y) (w : T → ℝ) (Q : T → X → ℝ)
    (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) (hQ0 : ∀ t x, 0 ≤ Q t x)
    (hQ1 : ∀ t, ∑ x, Q t x = 1) (u : T → ℝ) (hu0 : ∀ t, 0 ≤ u t) (hu1 : ∀ t, u t ≤ 1)
    (est : Y → ℝ) :
    (∑ t, w t * u t ^ 2 - (∑ t, w t * u t) ^ 2) -
        generatorInfo w (observationRows c Q) / 2 ≤
      ∑ t, ∑ x, w t * Q t x * (u t - est (c x)) ^ 2 := by
  set R := observationRows c Q with hRdef
  have hR0 : ∀ t y, 0 ≤ R t y := fun t y =>
    Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact hQ0 t x
      · exact le_rfl
  have hR1 : ∀ t, ∑ y, R t y = 1 := by
    intro t
    have h := sum_sliceMass_mul c (Q t) (fun _ => 1)
    simp only [mul_one] at h
    rw [hRdef]
    show ∑ y, sliceMass c (Q t) y = 1
    rw [h, hQ1 t]
  -- Group the loss by cells of the statistic.
  have hgroup : ∑ t, ∑ x, w t * Q t x * (u t - est (c x)) ^ 2 =
      ∑ y, ∑ t, w t * R t y * (u t - est y) ^ 2 := by
    rw [Finset.sum_comm (f := fun y t => w t * R t y * (u t - est y) ^ 2)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h := sum_sliceMass_mul c (Q t) (fun y => w t * (u t - est y) ^ 2)
    calc ∑ x, w t * Q t x * (u t - est (c x)) ^ 2
        = ∑ x, Q t x * (w t * (u t - est (c x)) ^ 2) :=
          Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ y, sliceMass c (Q t) y * (w t * (u t - est y) ^ 2) := h.symm
      _ = ∑ y, w t * R t y * (u t - est y) ^ 2 :=
          Finset.sum_congr rfl fun y _ => by
            rw [hRdef]
            unfold observationRows
            ring
  -- Quadratic minimisation in every cell.
  have hcell : ∀ y, ∑ t, w t * R t y * u t ^ 2 -
      (∑ t, w t * R t y * u t) ^ 2 / ∑ t, w t * R t y ≤
        ∑ t, w t * R t y * (u t - est y) ^ 2 :=
    fun y => quad_min (fun t => w t * R t y) u (fun t => mul_nonneg (hw0 t) (hR0 t y)) (est y)
  have hsq : ∑ y, ∑ t, w t * R t y * u t ^ 2 = ∑ t, w t * u t ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : ∑ y, w t * R t y * u t ^ 2 = w t * u t ^ 2 * ∑ y, R t y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, hR1 t, mul_one]
  have hlin : ∑ y, ∑ t, w t * R t y * u t = ∑ t, w t * u t := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : ∑ y, w t * R t y * u t = w t * u t * ∑ y, R t y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, hR1 t, mul_one]
  have hmass : ∑ y, ∑ t, w t * R t y = 1 := by
    rw [Finset.sum_comm]
    have : ∀ t, ∑ y, w t * R t y = w t := fun t => by rw [← Finset.mul_sum, hR1 t, mul_one]
    simp only [this]
    exact hw1
  -- Pinsker in every cell, summed.
  have hpin := Finset.sum_le_sum fun y (_ : y ∈ univ) =>
    cell_pinsker w R hw0 hw1 hR0 u hu0 hu1 y
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div] at hpin
  rw [hlin, hmass, ← generatorInfo_eq_sum_cellInfo w R hw0 hR0] at hpin
  have hq := Finset.sum_le_sum fun y (_ : y ∈ univ) => hcell y
  rw [Finset.sum_sub_distrib, hsq] at hq
  rw [hgroup]
  nlinarith [hpin, hq]

end Nightfall.GEv6.Extraction
