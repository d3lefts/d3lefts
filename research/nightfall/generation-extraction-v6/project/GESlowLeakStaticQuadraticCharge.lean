import Mathlib

namespace Nightfall.GEv6.HeatBath

theorem quadratic_static_energy_budget (V D E U W γ η : ℝ)
    (hg : 0<γ) (hg1 : γ≤1) (hU : 0≤U)
    (hD : D≤U) (hE : E≤2*W)
    (hcut : U+W≤γ^2*η/2) (hV : V≤(D+E/γ)/γ) :
    V≤η := by
  have hγ2 : 0<γ^2 := sq_pos_of_pos hg
  have hUE : γ*D+E≤2*(U+W) := by
    have h1 : γ*D≤γ*U := mul_le_mul_of_nonneg_left hD hg.le
    have h2 : γ*U≤U := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hg1 hU
    linarith [h1,h2,hE]
  have h := (le_div_iff₀ hg).mp hV
  have hh := mul_le_mul_of_nonneg_right h hg.le
  have hv : V*γ^2≤γ*D+E := by
    calc
      _ = (V*γ)*γ := by ring
      _ ≤ (D+E/γ)*γ := hh
      _ = γ*D+E := by field_simp
  apply (le_of_mul_le_mul_right ?_ hγ2)
  linarith [hv,hUE,hcut]

/-- The 13B coefficient-budget route fits within the printed numerical
product-Q2 charge after the allowed quadratic inverse-gap overhead. -/
theorem quadratic_static_charge_le_product_scale (B γ η : ℝ) (hg : 0<γ) (hη : 0<η) :
    ⌈(13*B)^2/(γ^2*η/2)⌉₊ ≤
      ⌈(4*((10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2)*B^2)/(γ^2*η)⌉₊ := by
  have hden : 0<γ^2*η := mul_pos (sq_pos_of_pos hg) hη
  have h10 : (100:ℝ)≤(10+2*Real.sqrt 2)^2 := by
    nlinarith [Real.sqrt_nonneg 2,sq_nonneg (2*Real.sqrt 2)]
  have h1 : (1:ℝ)≤(1+Real.sqrt 3)^2 := by
    nlinarith [Real.sqrt_nonneg 3,sq_nonneg (Real.sqrt 3)]
  have hC : (338:ℝ)≤4*((10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2) := by
    have h := mul_le_mul h10 h1 (by norm_num : (0:ℝ)≤1)
      (sq_nonneg (10+2*Real.sqrt 2))
    linarith
  apply Nat.ceil_mono
  have hnum := mul_le_mul_of_nonneg_right hC (sq_nonneg B)
  have h := div_le_div_of_nonneg_right hnum hden.le
  calc
    _ = 338*B^2/(γ^2*η) := by field_simp <;> ring
    _ ≤ _ := h

end Nightfall.GEv6.HeatBath
