import Main

/-! The finite probability transport layer of AST v2, §§1–2.
This is an actual finite model with normalized reference masses, densities and
a nonnegative coupled array. The complex Gram and lattice identifications are
separate manuscript obligations. -/
open scoped BigOperators
namespace Nightfall.WardSlopeCore

noncomputable def sourceEnvelope (k r : ℝ) : ℝ :=
  min 1 (r + Real.sqrt (k*r*(1-r)))

noncomputable def targetEnvelope (η p : ℝ) : ℝ :=
  (2*p+η+Real.sqrt (η^2+4*η*p*(1-p)))/(2*(1+η))

theorem le_sqrt_of_square (x y : ℝ) (hy : 0 ≤ y) (hx : x^2 ≤ y) :
    x ≤ Real.sqrt y := by
  have hs := Real.sq_sqrt hy
  have hn := Real.sqrt_nonneg y
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h)
    (show 0 < x+Real.sqrt y by linarith)
  nlinarith

-- AST equation (5), squared: no moment inequality is assumed.
theorem finite_centered_deviation {I : Type*} [Fintype I]
    (u rho z : I → ℝ) (m : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1)
    (hu1 : ∑ i, u i = 1) (hrho1 : ∑ i, u i*rho i = 1)
    (hm : ∑ i, u i*z i = m) :
    ((∑ i, u i*rho i*z i)-m)^2 ≤
      (∑ i, u i*(rho i-1)^2)*(m*(1-m)) := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => u i*(rho i-1)*(z i-m))
    (f := fun i => u i*(rho i-1)^2)
    (g := fun i => u i*(z i-m)^2)
    (fun i _ => mul_nonneg (hu i) (sq_nonneg _))
    (fun i _ => mul_nonneg (hu i) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))
  have hcenter :
      (∑ i, u i*(rho i-1)*(z i-m)) = (∑ i, u i*rho i*z i)-m := by
    calc
      _ = ∑ i, (u i*rho i*z i-u i*z i-m*(u i*rho i)+m*u i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hm, hrho1, hu1]
        ring
  have hv : (∑ i, u i*(z i-m)^2) ≤ m*(1-m) := by
    calc
      _ ≤ ∑ i, (u i*z i-(2*m)*(u i*z i)+m^2*u i) := by
        apply Finset.sum_le_sum
        intro i _
        have hzsq : z i^2 ≤ z i := by
          nlinarith [mul_nonneg (hz0 i) (sub_nonneg.mpr (hz1 i))]
        nlinarith [mul_nonneg (hu i) (sub_nonneg.mpr hzsq)]
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hm, hu1]
        ring
  have hchi : 0 ≤ ∑ i, u i*(rho i-1)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hu i) (sq_nonneg _))
  rw [hcenter] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hv hchi)

theorem source_envelope_bound (k r ps : ℝ)
    (hk : 0 ≤ k) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hps : ps ≤ 1) (hdev : (ps-r)^2 ≤ k*r*(1-r)) :
    ps ≤ sourceEnvelope k r := by
  unfold sourceEnvelope
  apply le_min hps
  have h := le_sqrt_of_square (ps-r) (k*r*(1-r))
    (mul_nonneg (mul_nonneg hk hr0) (sub_nonneg.mpr hr1)) hdev
  linarith

theorem target_envelope_bound (η p q pt : ℝ)
    (hη : 0 ≤ η) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpt : pt ≤ p) (hdev : (pt-q)^2 ≤ η*q*(1-q)) :
    q ≤ targetEnvelope η p := by
  let d : ℝ := η^2+4*η*p*(1-p)
  have hrest : 0 ≤ 4*η*p*(1-p) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hη) hp0) (sub_nonneg.mpr hp1)
  have hd : 0 ≤ d := by dsimp [d]; linarith [sq_nonneg η]
  have hηsqrt : η ≤ Real.sqrt d :=
    le_sqrt_of_square η d hd (by dsimp [d]; linarith)
  unfold targetEnvelope
  change q ≤ (2*p+η+Real.sqrt d)/(2*(1+η))
  apply (le_div_iff₀ (show 0 < 2*(1+η) by linarith)).2
  by_cases hqp : q ≤ p
  · have hle := mul_le_mul_of_nonneg_right hqp (show 0 ≤ 2*(1+η) by linarith)
    have hpbound : p*(2*(1+η)) ≤ 2*p+η+Real.sqrt d := by
      nlinarith [mul_nonneg hη (sub_nonneg.mpr hp1)]
    exact hle.trans hpbound
  · have hprod := mul_nonneg (sub_nonneg.mpr hpt)
      (show 0 ≤ 2*q-p-pt by linarith)
    have hs : (q-p)^2 ≤ η*q*(1-q) := by nlinarith
    have hquad : (1+η)*q^2-(2*p+η)*q+p^2 ≤ 0 := by nlinarith only [hs]
    have hmul := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 4*(1+η) by linarith) hquad
    have hcomp : (2*(1+η)*q-(2*p+η))^2 ≤ d := by
      dsimp [d]
      nlinarith only [hmul]
    have hroot := le_sqrt_of_square (2*(1+η)*q-(2*p+η)) d hd hcomp
    nlinarith only [hroot]

-- Exact normalized finite transport theorem, including arbitrary [0,1] deficits.
-- u,v are the reference laws; rho,tau are the two marginal densities.
theorem two_sided_finite_envelope {S T : Type*} [Fintype S] [Fintype T]
    (u rho X : S → ℝ) (v tau Y : T → ℝ) (π : S → T → ℝ)
    (r q k η : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hρ : ∀ i, 0 ≤ rho i) (hτ : ∀ i, 0 ≤ tau i)
    (hX0 : ∀ i, 0 ≤ X i) (hX1 : ∀ i, X i ≤ 1)
    (hY0 : ∀ i, 0 ≤ Y i) (hY1 : ∀ i, Y i ≤ 1)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1)
    (hρ1 : ∑ i, u i*rho i = 1) (hτ1 : ∑ i, v i*tau i = 1)
    (hr : ∑ i, u i*X i = r) (hq : ∑ i, v i*Y i = q)
    (hk0 : 0 ≤ k) (hη0 : 0 ≤ η)
    (hk : (∑ i, u i*(rho i-1)^2) ≤ k)
    (hη : (∑ i, v i*(tau i-1)^2) ≤ η)
    (hπ : ∀ a b, 0 ≤ π a b)
    (hS : ∀ a, ∑ b, π a b = u a*rho a)
    (hT : ∀ b, ∑ a, π a b = v b*tau b)
    (hflag : ∀ a b, π a b ≠ 0 → Y b ≤ X a) :
    q ≤ targetEnvelope η (sourceEnvelope k r) := by
  have hr0 : 0 ≤ r := by
    rw [← hr]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hu i) (hX0 i))
  have hr1 : r ≤ 1 := by
    rw [← hr, ← hu1]
    exact Finset.sum_le_sum (fun i _ => by nlinarith [mul_nonneg (hu i) (sub_nonneg.mpr (hX1 i))])
  have hq0 : 0 ≤ q := by
    rw [← hq]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hv i) (hY0 i))
  have hq1 : q ≤ 1 := by
    rw [← hq, ← hv1]
    exact Finset.sum_le_sum (fun i _ => by nlinarith [mul_nonneg (hv i) (sub_nonneg.mpr (hY1 i))])
  let ps := ∑ i, u i*rho i*X i
  let pt := ∑ i, v i*tau i*Y i
  have hps1 : ps ≤ 1 := by
    dsimp [ps]
    rw [← hρ1]
    exact Finset.sum_le_sum (fun i _ => by
      nlinarith [mul_nonneg (mul_nonneg (hu i) (hρ i)) (sub_nonneg.mpr (hX1 i))])
  have hsd : (ps-r)^2 ≤ k*r*(1-r) := by
    have hh := finite_centered_deviation u rho X r hu hX0 hX1 hu1 hρ1 hr
    exact hh.trans (by
      have hh' := mul_le_mul_of_nonneg_right hk (mul_nonneg hr0 (sub_nonneg.mpr hr1))
      nlinarith only [hh'])
  have htd : (pt-q)^2 ≤ η*q*(1-q) := by
    have hh := finite_centered_deviation v tau Y q hv hY0 hY1 hv1 hτ1 hq
    exact hh.trans (by
      have hh' := mul_le_mul_of_nonneg_right hη (mul_nonneg hq0 (sub_nonneg.mpr hq1))
      nlinarith only [hh'])
  have hps_eq : ps = ∑ a, ∑ b, π a b*X a := by
    dsimp [ps]
    simp_rw [← hS, Finset.sum_mul]
  have hpt_eq : pt = ∑ a, ∑ b, π a b*Y b := by
    calc
      pt = ∑ b, (∑ a, π a b)*Y b := by dsimp [pt]; simp_rw [hT]
      _ = ∑ b, ∑ a, π a b*Y b := by simp_rw [Finset.sum_mul]
      _ = ∑ a, ∑ b, π a b*Y b := Finset.sum_comm
  have horder : pt ≤ ps := by
    rw [hpt_eq, hps_eq]
    exact finite_filtered_transport π X Y hπ hflag
  have hpsp := source_envelope_bound k r ps hk0 hr0 hr1 hps1 hsd
  have hp0 : 0 ≤ sourceEnvelope k r := by
    unfold sourceEnvelope
    exact le_min (by norm_num) (add_nonneg hr0 (Real.sqrt_nonneg _))
  have hp1 : sourceEnvelope k r ≤ 1 := by
    unfold sourceEnvelope
    exact min_le_left _ _
  exact target_envelope_bound η (sourceEnvelope k r) q pt hη0 hp0 hp1
    (horder.trans hpsp) htd

-- Scalar binary transport optimality allows slack between transported masses,
-- not just the equality case used by the construction.
theorem binary_cost_with_slack (a b r q ps pt : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hrq : r ≤ q) (horder : pt ≤ ps) :
    (q-r)^2/(a+b) ≤ (ps-r)^2/a+(q-pt)^2/b := by
  have hc := binary_cost_lower a b 0 (ps-r+q-pt) (ps-r) ha hb
  have hcmp : (q-r)^2 ≤ (ps-r+q-pt)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr horder)
      (show 0 ≤ 2*(q-r)+(ps-pt) by linarith)]
  have hdiv := div_le_div_of_nonneg_right hcmp (le_of_lt (add_pos ha hb))
  calc
    _ ≤ (ps-r+q-pt)^2/(a+b) := hdiv
    _ ≤ _ := by
      convert hc using 1 <;> ring

-- The exact optimal transported mass lies in [r,q].
theorem binary_optimal_mass_in_interval (a b r q : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hrq : r ≤ q) :
    r ≤ (b*r+a*q)/(a+b) ∧ (b*r+a*q)/(a+b) ≤ q := by
  constructor
  · apply (le_div_iff₀ (add_pos ha hb)).2
    nlinarith [mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hrq)]
  · apply (div_le_iff₀ (add_pos ha hb)).2
    nlinarith [mul_nonneg (le_of_lt hb) (sub_nonneg.mpr hrq)]

-- Exact χ² of the two-point construction.
theorem bernoulli_chi_identity (r p : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    r*(p/r-1)^2+(1-r)*((1-p)/(1-r)-1)^2 = (p-r)^2/(r*(1-r)) := by
  have hr : r ≠ 0 := ne_of_gt hr0
  have hs : 1-r ≠ 0 := ne_of_gt (sub_pos.mpr hr1)
  field_simp [hr, hs] <;> ring

end Nightfall.WardSlopeCore
