import Route1LatentDegree
import ProductRowBound

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1LatentDegree
open Nightfall.ProductSpace.RowBound (HasProdDegreeLE)
noncomputable section
variable {I A U T : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype U] [DecidableEq U] [Nonempty U] [Fintype T]

def latentProjection (π : T → ℝ) (decode : T → I → U → A)
    (g : (I → A) → ℝ) (z : I → U) : ℝ :=
  ∑ θ, π θ * g (fun j => decode θ j (z j))

/-- Averaging out the label preserves degree; it does not use the degree
increase needed to retain the label as an extra coordinate. -/
theorem latent_projection_preserves_degree (π : T → ℝ) (decode : T → I → U → A)
    (g : (I → A) → ℝ) (d : ℕ) (hg : HasProdDegreeLE g d) :
    HasProdDegreeLE (latentProjection π decode g) d := by
  classical
  obtain ⟨a,ha0,ha⟩ := hg
  let term (θ : T) (S : Finset I) (t : I → A) (z : I → U) :=
    (π θ * a S t) * Nightfall.ProductSpace.RowBound.indMono S t
      (fun j => decode θ j (z j))
  have hterm (θ : T) (S : Finset I) (t : I → A) : DegreeLE (term θ S t) d := by
    by_cases hS : S.card ≤ d
    · refine degree_of_supported S _ ?_ d hS
      intro z z' hz
      unfold term Nightfall.ProductSpace.RowBound.indMono
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      exact congrArg (fun u => if decode θ i u = t i then (1:ℝ) else 0) (hz i hi)
    · have he := ha0 S (by omega) t
      simpa [term,he] using (degree_zero (ι := I) (α := U) d)
  have heq : latentProjection π decode g =
      fun z => ∑ θ,∑ S : Finset I,∑ t : I → A, term θ S t z := by
    funext z
    unfold latentProjection
    apply Finset.sum_congr rfl
    intro θ _
    rw [ha]
    simp_rw [Finset.mul_sum, term, mul_assoc]
  rw [heq]
  change DegreeLE _ _
  exact degree_sum _ d (fun θ => degree_sum _ d (fun S => degree_sum _ d (hterm θ S)))

/-- Finite weighted square contraction for the same seed pair across
all labels. No condition on the sign of the differences is needed. -/
theorem weighted_difference_square_contraction (π v : T → ℝ)
    (hπ : ∀ θ, 0 ≤ π θ) (hSum : ∑ θ, π θ = 1) :
    (∑ θ,π θ * v θ)^2 ≤ ∑ θ,π θ * (v θ)^2 := by
  let m := ∑ θ,π θ*v θ
  have h : 0 ≤ ∑ θ, π θ*(v θ-m)^2 :=
    Finset.sum_nonneg fun θ _ => mul_nonneg (hπ θ) (sq_nonneg _)
  have he : (∑ θ,π θ*(v θ-m)^2) = (∑ θ,π θ*(v θ)^2)-m^2 := by
    calc
      _ = ∑ θ, (π θ*(v θ)^2-(2*m)*(π θ*v θ)+m^2*π θ) := by
        exact Finset.sum_congr rfl fun θ _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hSum]
        change (∑ θ,π θ*(v θ)^2)-(2*m)*m+m^2*1 = (∑ θ,π θ*(v θ)^2)-m^2
        ring
  rw [he] at h
  exact sub_nonneg.mp h

theorem latent_projection_seed_pair_contraction
    (π : T → ℝ) (decode : T → I → U → A) (g : (I → A) → ℝ)
    (hπ : ∀ θ, 0 ≤ π θ) (hSum : ∑ θ,π θ = 1) (z z' : I → U) :
    (latentProjection π decode g z - latentProjection π decode g z')^2 ≤
      ∑ θ,π θ * (g (fun j => decode θ j (z j)) - g (fun j => decode θ j (z' j)))^2 := by
  unfold latentProjection
  rw [← Finset.sum_sub_distrib]
  simpa only [mul_sub] using weighted_difference_square_contraction π
    (fun θ => g (fun j => decode θ j (z j)) - g (fun j => decode θ j (z' j))) hπ hSum

end
end Nightfall.GEv6.LatentProjection
