import LogModels

namespace Nightfall.TensorCharacterV12.Wave3
open Finset Polynomial
set_option maxHeartbeats 8000000
theorem log_derivative_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.derivative (PowerSeries.logOf f)*f = PowerSeries.derivative f := by
  have hs : PowerSeries.HasSubst (f-1) := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  let H : PowerSeries R →ₐ[R] PowerSeries R := PowerSeries.substAlgHom hs
  have hh := congrArg H (PowerSeries.derivative_log_mul_one_add_X (A := R))
  rw [map_mul, map_add, map_one, PowerSeries.substAlgHom_X] at hh
  have h1 : H (PowerSeries.derivative (PowerSeries.log R))*f = 1 := by
    convert hh using 1 <;> ring
  have h2 : (PowerSeries.derivative (PowerSeries.log R)).subst (f-1)*f = 1 := by
    simpa only [H, PowerSeries.coe_substAlgHom] using h1
  rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hs, map_sub,
    PowerSeries.derivative_one, sub_zero]
  calc
    _ = ((PowerSeries.derivative (PowerSeries.log R)).subst (f-1)*f)*
        PowerSeries.derivative f := by ring
    _ = _ := by rw [h2,one_mul]

theorem log_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (f g : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.logOf (f*g) = PowerSeries.logOf f + PowerSeries.logOf g := by
  letI : HasUniqueDiv R := .of_module_rat R
  have hfg : PowerSeries.constantCoeff (f*g) = 1 := by simp [hf,hg]
  apply PowerSeries.derivative.ext
  · have h := log_derivative_mul (f*g) hfg
    have hF := log_derivative_mul f hf
    have hG := log_derivative_mul g hg
    have he : PowerSeries.derivative (PowerSeries.logOf (f*g))*(f*g) =
        (PowerSeries.derivative (PowerSeries.logOf f + PowerSeries.logOf g))*(f*g) := by
      rw [h, Derivation.leibniz, map_add]
      simp only [smul_eq_mul]
      calc
        _ = g*(PowerSeries.derivative f) + f*(PowerSeries.derivative g) := by ring
        _ = _ := by rw [← hF, ← hG]; ring
    have hu : IsUnit (f*g) := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hfg]; exact isUnit_one)
    obtain ⟨u,hu⟩ := hu
    rw [← hu] at he
    have he' := congrArg (fun z : PowerSeries R => z*(↑u⁻¹ : PowerSeries R)) he
    rw [← hu]
    simpa [mul_assoc] using he'
  · simp [PowerSeries.constantCoeff_logOf hf, PowerSeries.constantCoeff_logOf hg,
      PowerSeries.constantCoeff_logOf hfg]

theorem log_coeff_split {R : Type*} [CommRing R] [Algebra ℚ R]
    (f g : PowerSeries R) (hf : PowerSeries.constantCoeff f = 1)
    (hg : PowerSeries.constantCoeff g = 1) (n : ℕ) (phi : R →+ ℚ)
    (hF : phi (PowerSeries.coeff n (PowerSeries.logOf f)) = 0)
    (hG : phi (PowerSeries.coeff n (PowerSeries.logOf g)) = 0) :
    phi (PowerSeries.coeff n (PowerSeries.logOf (f*g))) = 0 := by
  rw [log_mul f g hf hg, map_add, map_add, hF,hG,add_zero]

end Nightfall.TensorCharacterV12.Wave3
