import Mathlib

/-! Section 11.4–11.7: certificate inequality algebra, with the Fourier
orthogonality and finite orbit facts explicitly left to separate modules.
These declarations do not claim to verify the rank-ball enumeration. -/
namespace Nightfall.GEv6
open Finset
theorem collision_pairing_bound {U : Type*} [Fintype U]
    (Fhat qhat : U → ℝ) (B : Finset U) (z : U)
    (hz : z ∈ B) (hqz : qhat z = 1)
    (hvanish : ∀ u ∈ B, u ≠ z → qhat u = 0)
    (hF : ∀ u, u ∉ B → Fhat u ≤ 0) (hq : ∀ u, 0 ≤ qhat u) :
    (∑ u, Fhat u*qhat u) ≤ Fhat z := by
  classical
  have hterm : ∀ u : U, Fhat u*qhat u ≤ if u = z then Fhat z else 0 := by
    intro u
    by_cases he : u = z
    · subst u
      simp [hqz]
    · rw [if_neg he]
      by_cases hm : u ∈ B
      · simp [hvanish u hm he]
      · exact mul_nonpos_of_nonpos_of_nonneg (hF u hm) (hq u)
  calc
    (∑ u, Fhat u*qhat u) ≤ ∑ u, if u = z then Fhat z else 0 :=
      Finset.sum_le_sum (fun u _ => hterm u)
    _ = Fhat z := by simp

/-- Converts the exact Fourier pairing upper bound into a collision cap.
The inputs are the unnormalized Walsh pairing and positive zero mass. -/
theorem collision_cap (M Fzero FhatZero qzero pairing : ℝ)
    (hM : 0 < M) (hF : 0 < Fzero)
    (hlower : M*Fzero*qzero ≤ pairing)
    (hupper : pairing ≤ FhatZero) :
    qzero ≤ FhatZero/(M*Fzero) := by
  apply (le_div_iff₀ (mul_pos hM hF)).2
  linarith [hlower.trans hupper]

/-- Normalization of the displayed k=3 and k=4 certificates, exact arithmetic. -/
theorem collision_ratios :
    (128 : ℚ)/65536 = 1/512 ∧
    (320 : ℚ)/(41*65536) = 5/41984 := by norm_num

/-- Total primal and dual mass, using the frozen v6 orbit weights.
Sign and orbit exhaustiveness are not asserted by this arithmetic lemma. -/
theorem collision_objectives :
    (1+23+24+48+12+10+10 : ℚ) = 128 ∧
    (1+27/2+54+6+27/2+36+4 : ℚ) = 128 ∧
    (41+243+36 : ℚ)/41 = 320/41 ∧
    (1+63/41+216/41 : ℚ) = 320/41 := by norm_num

theorem strict_entropy_gap_arithmetic : (41984 : ℕ) > 5*2^13 := by decide
end Nightfall.GEv6
