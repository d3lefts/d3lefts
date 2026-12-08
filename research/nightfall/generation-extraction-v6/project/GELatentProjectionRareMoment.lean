import GELatentProjectionRareThreshold

namespace Nightfall.GEv6.LatentProjection
open Finset
noncomputable section
variable {T : Type} [Fintype T]

/-- The exact rare mass threshold forces cubic information drift once the
finite Pinsker bound for the original coordinate is applied. -/
theorem cubic_information_of_rare_mass
    (π δ : T → ℝ) (v K D J : ℝ) (hp : ∀ θ, 0 ≤ π θ)
    (hv : 0 < v) (hK : 0 < K) (hD : 0 < D)
    (hm : v/(18*K) < ∑ θ ∈ univ.filter (fun θ => v/(72*D) < δ θ),π θ)
    (hPinsker : 2 * (∑ θ,π θ*(δ θ)^2) ≤ J) :
    v^3/(46656*K*D^2) < J := by
  classical
  let a := v/(72*D)
  let w := v/(18*K)
  have ha : 0 < a := by dsimp [a]; positivity
  have hterm (θ : T) : (if a < δ θ then π θ else 0)*a^2 ≤ π θ*(δ θ)^2 := by
    by_cases h : a < δ θ
    · rw [if_pos h]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h.le 2) (hp θ)
    · rw [if_neg h,zero_mul]
      exact mul_nonneg (hp θ) (sq_nonneg _)
  have hsum := Finset.sum_le_sum (fun θ (_ : θ ∈ univ) => hterm θ)
  rw [← Finset.sum_mul,← Finset.sum_filter] at hsum
  have hstrict := mul_lt_mul_of_pos_right hm (pow_pos ha 2)
  change w*a^2 < _ at hstrict
  have hbound : 2*(w*a^2) < J := by linarith
  have he : 2*(w*a^2) = v^3/(46656*K*D^2) := by
    dsimp [w,a]
    field_simp [hK.ne',hD.ne'] <;> ring
  simpa only [he] using hbound

end
end Nightfall.GEv6.LatentProjection
