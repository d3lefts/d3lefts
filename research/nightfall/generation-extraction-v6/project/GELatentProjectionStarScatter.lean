import GELatentProjectionStarSwitch
import GELatentProjectionRareEnergy
import GELatentProjectionRareThreshold

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog Nightfall.ProductSpace.RowBound
open Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype T] [DecidableEq T]

/-- If the actual coupled label scatter accounts for half the risk, at
least one original coordinate has rare-switch mass above the threshold. -/
theorem star_label_scatter_forces_rare_coordinate
    (P : T → I → A → ℝ) (q : I → A → ℝ) (κ : I → Seed A T → ℝ)
    (hκ : SeedCoupling P q κ) (π : T → ℝ) (hp : ∀ θ, 0 ≤ π θ)
    (hp1 : ∑ θ, π θ = 1)
    (g : (I → A) → ℝ) (d : ℕ) (hd : 0 < d)
    (hg : HasProdDegreeLE g d) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (v : ℝ) (hv : 0 < v) (hv1 : v ≤ 1) :
    let K := Real.pi^2*(d:ℝ)^2
    let η := v/(72*(d:ℝ)^2)
    let G := fun θ u => g (compOf θ u)
    let F := fun u => ∑ θ,π θ * G θ u
    v/2 ≤ (∑ u,seedMass κ u*(∑ θ,π θ*(G θ u-F u)^2)) →
    ∃ i, v/(18*K) < ∑ θ ∈ univ.filter (fun θ => η < tvd (P θ i) (q i)), π θ := by
  classical
  dsimp only
  let K := Real.pi^2*(d:ℝ)^2
  let η := v/(72*(d:ℝ)^2)
  let G := fun (θ : T) (u : I → Seed A T) => g (compOf θ u)
  let F := fun u => ∑ θ,π θ * G θ u
  let S : T → Finset I := fun θ => univ.filter (fun i => η < tvd (P θ i) (q i))
  let mid (θ : T) (u : I → Seed A T) (i : I) :=
    if i ∈ S θ then compOf θ u i else refOf u i
  let μ := seedMass κ
  let L := ∑ u,μ u*(∑ θ,π θ*(G θ u-F u)^2)
  let near := ∑ u,μ u*(∑ θ,π θ*(g (refOf u)-g (mid θ u))^2)
  let far := ∑ u,μ u*(∑ θ,π θ*(g (mid θ u)-G θ u)^2)
  let rare := fun i => ∑ θ ∈ univ.filter (fun θ => i ∈ S θ),π θ
  intro hL
  change v/2 ≤ L at hL
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hK : 0 < K := by dsimp [K]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η < 1 := by
    dsimp [η]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg ((d:ℝ)-1)]
  have hμ : ∀ u, 0 ≤ μ u := seedMass_nonneg κ hκ.nonneg
  have hμ1 : ∑ u,μ u=1 := seedMass_sum κ hκ.total
  have hsplit : L ≤ 2*(near+far) := label_scatter_le_switch_losses π μ G
    (fun θ u => g (mid θ u)) (fun u => g (refOf u)) hp hμ hp1
  have hfar : far ≤ 8*(d:ℝ)^2*η := by
    dsimp only [far]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ θ, π θ*(∑ u, μ u*(g (mid θ u)-G θ u)^2) := by
        apply Finset.sum_congr rfl
        intro θ _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
      _ ≤ ∑ θ,π θ*(8*(d:ℝ)^2*η) := by
        apply Finset.sum_le_sum
        intro θ _
        apply mul_le_mul_of_nonneg_left _ (hp θ)
        exact star_seed_small_switch P q κ hκ g d hg hb (S θ) θ η hη hη1
          (fun i hi => le_of_not_gt (fun h => hi (by simp [S,h])))
      _ = _ := by rw [← Finset.sum_mul,hp1,one_mul]
  have hnear (h : ∀ i, rare i ≤ v/(18*K)) : near ≤ K*(v/(18*K)) := by
    calc
      _ ≤ ∑ u, μ u*(K*(v/(18*K))) := by
        apply Finset.sum_le_sum
        intro u _
        apply mul_le_mul_of_nonneg_left _ (hμ u)
        exact weighted_rare_switch_energy g d hg hb (refOf u) (fun θ => mid θ u) π hp
          S (fun θ i hi => by simp [mid,hi]) (v/(18*K)) (by positivity) h
      _ = _ := by rw [← Finset.sum_mul,hμ1,one_mul]
  obtain ⟨i,hi⟩ := rare_coordinate_of_label_scatter rare v K ((d:ℝ)^2) L near far
    hv hK (by positivity) hL hsplit hfar hnear
  exact ⟨i, by simpa only [rare,S,Finset.mem_filter,Finset.mem_univ,true_and] using hi⟩

end
end Nightfall.GEv6.LatentProjection
