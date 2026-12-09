import GESlowLeakSeparatorRule
import HilbertAdaptiveDrift

namespace Nightfall.GEv6
open Finset Nightfall.HilbertAdaptiveDrift
noncomputable section
variable {H : Type} [Fintype H]

/-- Exact averaging step for the L10 expected potential. The joint
conditional drift must hold at all reached histories; no drift of the
mean is asserted independently. -/
theorem separator_quadratic_average_drift
    (w p : ℕ → H → ℝ) (κ : ℝ) (hκ : 0≤κ)
    (hw0 : ∀ n h,0≤w n h) (hw1 : ∀ n,∑ h,w n h=1)
    (step : ∀ n, (∑ h,w (n+1) h*p (n+1) h)≤
      ∑ h,w n h*(p n h-κ*(p n h)^2)) :
    ∀ n, (∑ h,w (n+1) h*p (n+1) h)≤
      (∑ h,w n h*p n h)-κ*(∑ h,w n h*p n h)^2 := by
  intro n
  let m := ∑ h,w n h*p n h
  have hv : 0≤∑ h,w n h*(p n h-m)^2 :=
    sum_nonneg fun h _ => mul_nonneg (hw0 n h) (sq_nonneg _)
  have he : (∑ h,w n h*(p n h-m)^2)=(∑ h,w n h*(p n h)^2)-m^2 := by
    calc
      _ = ∑ h,(w n h*(p n h)^2-(2*m)*(w n h*p n h)+w n h*m^2) := by
        exact sum_congr rfl fun h _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,hw1,one_mul]
        change (∑ h,w n h*(p n h)^2)-2*m*m+m^2 = _
        ring
  have hsq : m^2≤∑ h,w n h*(p n h)^2 := by linarith
  refine (step n).trans ?_
  have hnorm : ∑ h,w n h*(p n h-κ*(p n h)^2) =
      m-κ*(∑ h,w n h*(p n h)^2) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,Finset.mul_sum]
    apply congrArg (fun x : ℝ => m-x)
    exact sum_congr rfl fun h _ => by ring
  rw [hnorm]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hsq hκ) m

/-- Once the source family supplies the exact drift (and risk below the
potential), the printed reciprocal stopping cost has no hidden logarithm. -/
theorem separator_quadratic_expected_budget
    (w p : ℕ → H → ℝ) (C η : ℝ) (hC : 0<C) (hη : 0<η)
    (hw0 : ∀ n h,0≤w n h) (hw1 : ∀ n,∑ h,w n h=1) (hp : ∀ n h,0≤p n h)
    (step : ∀ n, (∑ h,w (n+1) h*p (n+1) h)≤
      ∑ h,w n h*(p n h-(1/C)*(p n h)^2)) :
    (∑ h,w ⌈C/η⌉₊ h*p ⌈C/η⌉₊ h)≤η := by
  let P := fun n => ∑ h,w n h*p n h
  have hh := separator_quadratic_average_drift w p (1/C) (by positivity) hw0 hw1 step
  have hp' (n : ℕ) : 0≤P n := sum_nonneg fun h _ => mul_nonneg (hw0 n h) (hp n h)
  have hk : C≤((⌈C/η⌉₊:ℕ):ℝ)*η := (div_le_iff₀ hη).1 (Nat.le_ceil _)
  apply hard_budget_from_quadratic_drift P (1/C) η (by positivity) hη hp' hh
  change 1≤((⌈C/η⌉₊:ℕ):ℝ)*(1/C)*η
  have he : ((⌈C/η⌉₊:ℕ):ℝ)*(1/C)*η = (((⌈C/η⌉₊:ℕ):ℝ)*η)/C := by ring
  rw [he]
  exact (le_div_iff₀ hC).2 (by simpa using hk)

end
end Nightfall.GEv6
