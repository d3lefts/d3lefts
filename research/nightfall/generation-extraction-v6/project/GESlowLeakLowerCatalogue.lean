import GESlowLeakProfileSound

namespace Nightfall.GEv6
open Finset Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A T : Type} [Fintype I] [Fintype A] [Fintype T] [DecidableEq I] [DecidableEq A]

/-- Transfer the admissible information witness to the observation
problem's cost, without strengthening the fixed-assignment cap. -/
theorem canonical_witness_le_observation_cost
    (d n k : ℕ) (τ η γ : ℝ) (hτ : 0 ≤ τ) (hη : 0 ≤ η)
    (w : T → ℝ) (Q : T → (I → A) → ℝ)
    (hw0 : ∀ t,0 ≤ w t) (hw1 : ∑ t,w t=1)
    (hQ0 : ∀ t x,0 ≤ Q t x) (hQ1 : ∀ t,∑ x,Q t x=1)
    (u : T → ℝ) (hu0 : ∀ t,0 ≤ u t) (hu1 : ∀ t,u t≤1)
    (f : (I → A) → ℝ) (hb : ∀ x,0 ≤ f x ∧ f x≤1) (hd : HasProdDegreeLE f d)
    (hf : (∑ t,∑ x,w t*Q t x*(u t-f x)^2) ≤ η)
    (hmargin : (Real.sqrt τ + Real.sqrt η)^2 ≤
      (∑ t,w t*u t^2-(∑ t,w t*u t)^2)-γ)
    (hobs : ObservationCostAt (mixture w Q) d τ n)
    (hk : actualInformationWitness w Q γ k) : k ≤ n := by
  obtain ⟨r,hfit,hloss⟩ := hobs f hb hd
  let obs : I → (I → A) → A := fun i x => x i
  let est : ↥(possibleReadTranscripts r) → ℝ := fun h => evalRecorded r h.1
  apply canonical_information_witness_sound w Q hw0 hw1 hQ0 hQ1 r n hfit u hu0 hu1 est γ k _ hk
  refine le_trans ?_ hmargin
  let p := fun z : T × (I → A) => w z.1*Q z.1 z.2
  let uu := fun z : T × (I → A) => u z.1
  let ff := fun z : T × (I → A) => f z.2
  let gg := fun z : T × (I → A) => est (treeTranscript obs r z.2)
  have hest (x : I → A) : est (treeTranscript obs r x) = evalRead obs x r :=
    eval_on_recorded_path obs x r
  have hg : (∑ z,p z*(ff z-gg z)^2) ≤ τ := by
    rw [Fintype.sum_prod_type]
    simp only [p,ff,gg,hest]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rw [treeLoss_eq_original_mse] at hloss
    exact hloss
  have h := weighted_two_stage_mse p uu ff gg η τ
    (fun z => mul_nonneg (hw0 z.1) (hQ0 z.1 z.2)) hη hτ
    (by rw [Fintype.sum_prod_type]; exact hf) hg
  rw [Fintype.sum_prod_type] at h
  exact h

/-- With any independently sound imported lower rules, the cited maximum
exists. The bound uses soundness, not an arbitrary boundedness premise. -/
theorem canonical_lower_catalogue_has_greatest
    (w : T → ℝ) (Q : T → (I → A) → ℝ) (γ : ℝ)
    (other : Set ℕ) (n : ℕ)
    (hc : ∀ k, actualInformationWitness w Q γ k → k ≤ n)
    (ho : ∀ k ∈ other, k ≤ n) :
    ∃ k, IsGreatest ({j | actualInformationWitness w Q γ j} ∪ other) k := by
  classical
  let S := {j | actualInformationWitness w Q γ j} ∪ other
  let F := (range (n+1)).filter fun j => j ∈ S
  have h0 : 0 ∈ S := by
    left
    intro m hm
    omega
  have hF : F.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ n),h0⟩⟩
  refine ⟨F.max' hF, (mem_filter.mp (max'_mem F hF)).2,?_⟩
  intro j hj
  have hjn : j ≤ n := hj.elim (hc j) (ho j)
  exact le_max' F j (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hjn),hj⟩)

end
end Nightfall.GEv6
