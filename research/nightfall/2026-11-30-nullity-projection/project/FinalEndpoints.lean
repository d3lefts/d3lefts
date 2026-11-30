import ManuscriptTerminals

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-- Section 7.2 with the effective norm cost one: no projection norm
loss is paid on a code with dual distance above 2d. -/
theorem high_distance_observation (a : I→V) (p : Poly I ℝ) (d Q : ℕ)
    (hd : 0<d) (hQ : 0<Q) (B : ℝ) (hp : Degree d p) (hb : Bounded p B)
    (hdist : ∀ S : Finset I,S.Nonempty→S.card≤2*d→frequency a S≠0) :
    ∃ J : Finset I,∃ g : Poly I ℝ,
      J.card≤min (Fintype.card I) Q ∧
      (∀ S,¬S⊆J→g S=0) ∧ sourceRisk a p g≤(D d*B)^2/(4*Q) := by
  classical
  by_cases hs : Q<Fintype.card I
  · have he := project_high_distance a p d hp hdist
    have hroot : (∑ i,rootInfluence (project a d p) i)≤D d*B := by
      rw [he]
      exact scalar_root_unconditional p d B hd hp hb
    obtain ⟨J,hJ,herr⟩ := observation_from_root_budget a p d Q hp hQ hs _ hroot
    refine ⟨J,truncate J p,by simp [hJ,min_eq_right hs.le],
      fun S hS=>by simp [truncate,hS],?_⟩
    simpa [he,high_distance_K a d hdist] using herr
  · refine ⟨univ,p,by simp [min_eq_left (Nat.le_of_not_gt hs)],?_,?_⟩
    · intro S hS
      exact (hS (Finset.subset_univ S)).elim
    · simp [sourceRisk]
      positivity

/-- A known constant or zero target needs no original-coordinate reads,
including clipped transfer on every law for bounded acceptance. -/
theorem degree_zero_clipped_transfer (p : Poly I ℝ) (hp : Degree 0 p)
    (hb : ∀ x,SignCube x→evaluate p x∈Set.Icc (0:ℝ) 1)
    (ν : Law (SignAssignment I)) :
    expect ν (fun x=>(evaluate p (toSigns x)-clip01 (p ∅))^2)=0 := by
  have h := hb (fun _=>1) (by intro i; simp)
  rw [degree_zero_constant p hp] at h
  have hc : clip01 (p ∅)=p ∅ := by unfold clip01; rw [min_eq_right h.2,max_eq_right h.1]
  simp [hc,expect,degree_zero_constant p hp]

/-- Operator layers commute directly, as polynomials of one fixed
kernel H. This is not needed to assume or change their evaluation order. -/
theorem layer_commute (a : I→V) (j k : ℕ) (S R : Finset I) :
    compose (layer a j) (layer a k) S R=compose (layer a k) (layer a j) S R := by
  classical
  unfold compose layer
  simp only [add_mul,mul_add,Finset.sum_add_distrib]
  have hl (c : ℝ) : (∑ U : Finset I,identityKernel S U*(H a U R/c))=H a S R/c := by
    simp [identityKernel,ite_mul]
  have hr (c : ℝ) : (∑ U : Finset I,(H a S U/c)*identityKernel U R)=H a S R/c := by
    simp [identityKernel,mul_ite]
  rw [hl,hl,hr,hr]
  have hx : (∑ U : Finset I,H a S U/((2:ℝ)^j-1)*(H a U R/((2:ℝ)^k-1)))=
      ∑ U : Finset I,H a S U/((2:ℝ)^k-1)*(H a U R/((2:ℝ)^j-1)) := by
    apply Finset.sum_congr rfl
    intro U _
    simp only [div_eq_mul_inv]
    ring
  rw [hx]
  ring

section Physical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Rank zero means zero image (not merely finrank=0 on an infinite
space). It therefore gives constant-zero acceptance. -/
theorem zero_image_effect (M : Operator E)
    (h : LinearMap.range M.toLinearMap=⊥) : M=0 := by
  ext x
  have hx : M x∈LinearMap.range M.toLinearMap := ⟨x,rfl⟩
  rw [h] at hx
  simpa using hx

theorem pure_complement_acceptance (P : Option I→Operator E) (U : ℕ→Operator E)
    (ψ : E) (M : Operator E) (T : ℕ) (hψ : ‖ψ‖=1)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (hU : ∀ j x,‖U j x‖=‖x‖)
    (x : I→ℝ) (hx : SignCube x) :
    acceptance (fun i=>(P i).toLinearMap) (fun i=>(U i).toLinearMap)
      ψ (1-M).toLinearMap T x =
      1-acceptance (fun i=>(P i).toLinearMap) (fun i=>(U i).toLinearMap)
      ψ M.toLinearMap T x := by
  have hn := circuit_norm_eq P U hP hsum hU T x hx ψ
  rw [hψ,circuitOperator_apply] at hn
  unfold acceptance
  simp only [ContinuousLinearMap.toLinearMap_sub,LinearMap.sub_apply,
    ContinuousLinearMap.toLinearMap_one,LinearMap.one_apply,inner_sub_right,
    Complex.sub_re,inner_self_eq_norm_sq_to_K,Complex.ofReal_re,hn,one_pow]

/-- The complementary estimator reads exactly the same original
coordinates and has exactly the same bad-event probability. -/
theorem pure_complement_bad (a : I→V) (P : Option I→Operator E) (U : ℕ→Operator E)
    (ψ : E) (M : Operator E) (T : ℕ) (hψ : ‖ψ‖=1)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (hU : ∀ j x,‖U j x‖=‖x‖)
    (g : Secret V→ℝ) (ε : ℝ) :
    sourceBad a
      (fun s=>acceptance (fun i=>(P i).toLinearMap) (fun i=>(U i).toLinearMap)
        ψ (1-M).toLinearMap T (source a s))
      (fun s=>1-g s) ε =
    sourceBad a
      (fun s=>acceptance (fun i=>(P i).toLinearMap) (fun i=>(U i).toLinearMap)
        ψ M.toLinearMap T (source a s)) g ε := by
  simp_rw [pure_complement_acceptance P U ψ M T hψ hP hsum hU _ (source_sign a _)]
  exact complement_bad_eq a _ g ε

end Physical
end
end Nightfall.BinaryCharacterV1
