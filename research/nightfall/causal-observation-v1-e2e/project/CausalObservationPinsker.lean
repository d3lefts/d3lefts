import CausalObservationBudget

/-! Sharp finite Pinsker in the existing Route1 KL and TV normalization.
The scalar rational lower bound is proved by two derivative tests.
No change to the archived weaker Route1 entropy module. -/
namespace Nightfall.CausalObservation
open Finset Real Set
open Nightfall.Route1Polylog
open Nightfall.ProductSpace.Mixture

noncomputable def pinGap (x : ℝ) : ℝ :=
  x*Real.log x-x+1-(3/2)*(x-4+9/(x+2))

noncomputable def pinSlope (x : ℝ) : ℝ :=
  Real.log x-3/2+(27/2)/(x+2)^2

theorem pinGap_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt pinGap (pinSlope x) x := by
  have hne : x+2 ≠ 0 := by linarith
  have hid := hasDerivAt_id x
  have hl := Real.hasDerivAt_log hx.ne'
  have hr := (hasDerivAt_const x (9:ℝ)).div (hid.add_const 2) hne
  have h := (((hid.mul hl).sub hid).add_const 1).sub
    (((hid.sub_const 4).add hr).const_mul (3/2:ℝ))
  convert h using 1 <;> first | rfl | (dsimp [pinSlope]; field_simp [hx.ne',hne] <;> ring)

theorem pinSlope_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt pinSlope (1/x-27/(x+2)^3) x := by
  have hne : x+2 ≠ 0 := by linarith
  have h := ((Real.hasDerivAt_log hx.ne').sub_const (3/2:ℝ)).add
    ((hasDerivAt_const x (27/2:ℝ)).div
      (((hasDerivAt_id x).add_const 2).pow 2) (pow_ne_zero _ hne))
  convert h using 1 <;> first | rfl | (field_simp [hx.ne',hne] <;> ring)

theorem pinSlope_mono : MonotoneOn pinSlope (Set.Ioi (0:ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun x hx => (pinSlope_deriv hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun x hx => (pinSlope_deriv hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    have hx' : 0 < x := hx
    rw [(pinSlope_deriv hx').deriv]
    apply sub_nonneg.mpr
    have hpos : 0 < (x+2)^3 := by positivity
    rw [div_le_div_iff₀ hpos hx']
    have h := mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+8 by linarith)
    nlinarith only [h]

theorem pinGap_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ pinGap x := by
  have h1 : pinGap 1 = 0 := by norm_num [pinGap]
  have hs : pinSlope 1 = 0 := by norm_num [pinSlope]
  by_cases h : 1 ≤ x
  · have hm : MonotoneOn pinGap (Set.Icc 1 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro y hy
        exact (pinGap_deriv (show 0 < y by linarith [hy.1])).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        intro y hy
        exact (pinGap_deriv (show 0 < y by linarith [hy.1])).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro y hy
        have hy0 : 0 < y := by linarith [hy.1]
        rw [(pinGap_deriv hy0).deriv, ← hs]
        exact pinSlope_mono (by norm_num) hy0 hy.1.le
    simpa [h1] using hm (show (1:ℝ) ∈ Set.Icc 1 x from ⟨le_rfl,h⟩)
      (show x ∈ Set.Icc 1 x from ⟨h,le_rfl⟩) h
  · have hle : x ≤ 1 := le_of_not_ge h
    have hm : AntitoneOn pinGap (Set.Icc x 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro y hy
        exact (pinGap_deriv (lt_of_lt_of_le hx hy.1)).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        intro y hy
        exact (pinGap_deriv (lt_trans hx hy.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro y hy
        have hy0 := lt_trans hx hy.1
        rw [(pinGap_deriv hy0).deriv, ← hs]
        exact pinSlope_mono hy0 (by norm_num) hy.2.le
    simpa [h1] using hm (show x ∈ Set.Icc x 1 from ⟨le_rfl,hle⟩)
      (show (1:ℝ) ∈ Set.Icc x 1 from ⟨hle,le_rfl⟩) hle

theorem pin_scalar (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hdom : 0 < p → 0 < q) :
    (3/2)*(p-q)^2/(p+2*q) ≤ p*(Real.log p-Real.log q)-p+q := by
  rcases hp.eq_or_lt with hz | hpos
  · rw [← hz]
    by_cases h : q = 0
    · simp [h]
    · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm h)
      rw [div_le_iff₀ (by positivity : 0 < (0:ℝ)+2*q)]
      simp only [zero_sub, neg_sq, zero_mul, sub_zero, zero_add]
      nlinarith [sq_nonneg q]
  · have hqpos := hdom hpos
    have h := mul_nonneg hq (pinGap_nonneg (div_pos hpos hqpos))
    have hd : p/q+2 ≠ 0 := by positivity
    have hrat : q*((p/q)-4+9/(p/q+2)) = (p-q)^2/(p+2*q) := by
      field_simp [hqpos.ne',hd,show p+2*q ≠ 0 by positivity] <;> ring
    dsimp [pinGap] at h
    rw [Real.log_div hpos.ne' hqpos.ne'] at h
    have he : q*(p/q* (Real.log p-Real.log q)-p/q+1 -
        (3/2)*(p/q-4+9/(p/q+2))) =
        p*(Real.log p-Real.log q)-p+q-(3/2)*((p-q)^2/(p+2*q)) := by
      rw [← hrat]
      field_simp [hqpos.ne',hd] <;> ring
    rw [he] at h
    linarith

variable {α : Type} [Fintype α] [DecidableEq α]

theorem sharp_pinsker (p q : α → ℝ) (hp0 : ∀ b, 0 ≤ p b)
    (hq0 : ∀ b, 0 ≤ q b) (hp1 : ∑ b, p b = 1) (hq1 : ∑ b, q b = 1)
    (hdom : ∀ b, 0 < p b → 0 < q b) :
    2*tvd p q^2 ≤ kl p q := by
  classical
  let w : α → ℝ := fun b => p b+2*q b
  let a : α → ℝ := fun b => |p b-q b|/Real.sqrt (w b)
  let c : α → ℝ := fun b => Real.sqrt (w b)
  have hw (b : α) : 0 ≤ w b := by dsimp [w]; positivity
  have hw1 : ∑ b, w b = 3 := by
    simp only [w,Finset.sum_add_distrib,← Finset.mul_sum,hp1,hq1]; norm_num
  have hf (b : α) : a b*c b = |p b-q b| := by
    rcases (hw b).eq_or_lt with hz | hp
    · have h1 : p b = 0 := by dsimp [w] at hz; linarith [hp0 b,hq0 b]
      have h2 : q b = 0 := by dsimp [w] at hz; linarith [hp0 b,hq0 b]
      simp [a,c,h1,h2]
    · dsimp [a,c]; exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne'
  have ha (b : α) : a b^2 = (p b-q b)^2/w b := by
    dsimp [a]
    rw [div_pow,sq_abs,Real.sq_sqrt (hw b)]
  have hc (b : α) : c b^2 = w b := Real.sq_sqrt (hw b)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ a c
  simp_rw [hf,ha,hc,hw1] at hcs
  have hkl : (3/2)*(∑ b, (p b-q b)^2/w b) ≤ kl p q := by
    rw [Finset.mul_sum]
    have hs := Finset.sum_le_sum (s := (univ : Finset α)) (fun b _ =>
      pin_scalar (p b) (q b) (hp0 b) (hq0 b) (hdom b))
    have he (b : α) : (3/2)*((p b-q b)^2/w b) = (3/2)*(p b-q b)^2/(p b+2*q b) := by
      dsimp [w]; ring
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hp1,hq1,sub_add_cancel] at hs
    exact hs
  rw [l1_eq_two_tvd p q hp1 hq1] at hcs
  nlinarith only [hcs,hkl]

variable {ι Θ : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ] [DecidableEq Θ]

theorem sharp_posterior_pinsker (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (v : Θ → ℝ) (hv : ∀ θ, 0 ≤ v θ) (hV : 0 < Vs v) (j : ι) :
    2*(∑ θ, v θ*tvd (P θ j) (qmix P v j)^2) ≤
      ∑ θ, v θ*kl (P θ j) (qmix P v j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro θ _
  rcases (hv θ).eq_or_lt with hz | hp
  · rw [← hz]; simp
  · have h := sharp_pinsker (P θ j) (qmix P v j) (hP0 θ j)
      (qmix_nonneg P hP0 v hv j) (hP1 θ j) (qmix_sum P hP1 v hV j) (fun b hb => by
        unfold qmix
        exact div_pos (lt_of_lt_of_le (mul_pos hp hb)
          (Finset.single_le_sum (fun θ' _ => mul_nonneg (hv θ') (hP0 θ' j b)) (mem_univ θ))) hV)
    have hh := mul_le_mul_of_nonneg_left h (hv θ)
    nlinarith only [hh]

#print axioms Nightfall.CausalObservation.pin_scalar
#print axioms Nightfall.CausalObservation.sharp_pinsker
#print axioms Nightfall.CausalObservation.sharp_posterior_pinsker
end Nightfall.CausalObservation
