import GESlowLeakWynerGamma

namespace Nightfall.GEv6
open Nightfall.Route1Polylog
noncomputable section

/-- A polynomial in degree and reciprocal tolerance that bounds the
literal prefactor in the rounded Wyner-depth budget. -/
def slowLeakBudgetPolynomial (x t : ℝ) : ℝ :=
  let K := Real.pi ^ 2 * x ^ 2 / 2
  let H := (Real.pi ^ 2 * (x+1)^2)^3 / Real.sqrt (3/12500) * 8^3 * t^6
  1 + 4 * ((K/2)*H + ((512*x^2)^2*(16*K))*H^3)*t

theorem slow_leak_prefactor_polynomial (d : ℕ) (hd : 1 ≤ d)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    slowLeakPrefactor d δ ≤ slowLeakBudgetPolynomial d (1/δ) := by
  let x : ℝ := d
  let K := Real.pi ^ 2 * x ^ 2 / 2
  let D := Real.pi ^ 2 * (x+1)^2
  let C := Real.sqrt (3/12500)
  let τ := δ^2/8
  let G := gam d τ
  let H := D^3/C*8^3*(1/δ)^6
  let B := ((512*x^2)^2*(16*K))
  have hx : 0 < x := by
    have h : 0 < d := by omega
    change (0 : ℝ) < (d : ℝ)
    exact_mod_cast h
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 1 := by
    dsimp [τ]
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
  have hG : 0 < G := gam_pos d τ hτ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hrec : 1/G ≤ H := by
    have h := slow_leak_gamma_reciprocal d τ hτ hτ1
    change 1/G ≤ D^3/(C*τ^3) at h
    refine h.trans_eq ?_
    dsimp [H,τ]
    field_simp [hC.ne',hδ.ne']
    <;> ring
  have hA : slowLeakWynerA d τ ≤ (K/2)*H := by
    change K/(2*G) ≤ (K/2)*H
    have he : K/(2*G) = (K/2)*(1/G) := by
      field_simp [hG.ne']
      <;> ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hrec (by positivity)
  have hden : etaC d τ ^ 2 * w0C K d τ = G^3/B := by
    change (G/(512*x^2))^2 * (G/(16*K)) = G^3/B
    dsimp [B]
    field_simp [hx.ne', hK.ne']
  have hsecond : slowLeakWynerB d τ ≤ B*H^3 := by
    change 1/(etaC d τ ^ 2 * w0C K d τ) ≤ B*H^3
    rw [hden, div_div_eq_mul_div, one_mul]
    have he : B/G^3 = B*(1/G)^3 := by
      field_simp [hG.ne']
      <;> ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrec 3) hB
  change 1 + 4*(slowLeakWynerA d τ+slowLeakWynerB d τ)/δ ≤
    1 + 4*((K/2)*H+B*H^3)*(1/δ)
  rw [div_eq_mul_inv, one_div]
  exact add_le_add (show (1:ℝ) ≤ 1 from le_rfl)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hA hsecond) (show (0:ℝ) ≤ 4 by norm_num))
      (inv_nonneg.mpr hδ.le))

end
end Nightfall.GEv6
