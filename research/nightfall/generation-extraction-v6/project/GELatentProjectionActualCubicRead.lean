import GELatentProjectionRareMoment
import Route1WynerSimulation

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype T] [DecidableEq T]

/-- Charge the rare-mass alternative to the actual single-read KL drift of
the repository's original-coordinate posterior, not a proposed potential. -/
theorem actual_cubic_read_drift
    (P : T → I → A → ℝ) (hP0 : ∀ θ i a, 0 ≤ P θ i a)
    (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (π : T → ℝ) (hπ : ∀ θ, 0 ≤ π θ) (hπ1 : ∑ θ,π θ=1)
    (i : I) (v K D : ℝ) (hv : 0 < v) (hK : 0 < K) (hD : 0 < D)
    (hm : v/(18*K) < ∑ θ ∈ univ.filter
      (fun θ => v/(72*D) < tvd (P θ i) (qmix P π i)), π θ) :
    v^3/(93312*K*D^2) < ∑ θ,π θ * kl (P θ i) (qmix P π i) := by
  have hV : 0 < Vs π := by unfold Vs; rw [hπ1]; norm_num
  letI : Nonempty T := by
    by_cases h : Nonempty T
    · exact h
    · letI : IsEmpty T := ⟨fun t => h ⟨t⟩⟩
      simp at hπ1
  have hKL := kl_sum_ge P hP0 hP1 π hπ hV i
  have h := cubic_information_of_rare_mass π (fun θ => tvd (P θ i) (qmix P π i))
    v K D (2*(∑ θ,π θ*kl (P θ i) (qmix P π i))) hπ hv hK hD hm (by linarith)
  have he : v^3/(46656*K*D^2) = 2*(v^3/(93312*K*D^2)) := by
    field_simp [hK.ne',hD.ne'] <;> ring
  rw [he] at h
  linarith

end
end Nightfall.GEv6.LatentProjection
