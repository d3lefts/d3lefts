import GSPAffineInformation
import GSPConditional

namespace Nightfall.GSP.Information
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.Predictive
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

/-- Generator objective infimum, with no assumption of attainment. -/
theorem wyner_lower_of_generator (p : Plant X → ℝ) (G : Generator ProductLaw p) :
    wyner p≤G.cost := by
  apply csInf_le
  · exact ⟨0,by rintro v ⟨H,rfl⟩; exact generator_nonnegative p H⟩
  · exact ⟨G,rfl⟩

theorem approximate_generator (p : Plant X → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (δ : ℝ) (hδ : 0<δ) :
    ∃ G : Generator ProductLaw p,G.cost<wyner p+δ := by
  obtain ⟨G,_⟩ := point_generator p hp hp1
  have hne : {v : ℝ | ∃ H : Generator ProductLaw p,H.cost=v}.Nonempty := ⟨G.cost,G,rfl⟩
  have h : sInf {v : ℝ | ∃ H : Generator ProductLaw p,H.cost=v}<wyner p+δ := by
    change wyner p<wyner p+δ
    linarith
  obtain ⟨v,⟨H,rfl⟩,hv⟩ := exists_lt_of_csInf_lt hne h
  exact ⟨H,hv⟩

/-- Generalization of GE's component assembly to zero-probability
cells: those cells get an arbitrary normalized point law and weight
zero, so no impossible generator of a zero measure is requested. -/
theorem assemble_positive_generators {Z : Type} [Fintype Z] [DecidableEq Z]
    (p : Plant X → ℝ) (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (z : Plant X → Z) (x0 : Plant X)
    (G : ∀ k,Generator ProductLaw
      (if 0<sliceMass z p k then conditionalMass z p k else point x0)) :
    ∃ H : Generator ProductLaw p,H.cost=entropy (sliceMass z p)+
      ∑ k,sliceMass z p k*(G k).cost := by
  classical
  let T := Σ k : Z, Fin (G k).n
  let w : T → ℝ := fun t=>sliceMass z p t.1*(G t.1).w t.2
  let Q : T → Plant X → ℝ := fun t=>(G t.1).Q t.2
  have hw0 : ∀ t,0≤w t := fun t=>mul_nonneg (slice_nonneg z p hp t.1) ((G t.1).w_nonneg t.2)
  have hw1 : ∑ t,w t=1 := by
    dsimp [w,T]
    rw [Fintype.sum_sigma' (fun (k : Z) (t : Fin (G k).n)=>sliceMass z p k*(G k).w t)]
    simp only [←Finset.mul_sum,Generator.w_total,mul_one]
    rw [slice_mass_total,hp1]
  have hrow (k : Z) (x : Plant X) :
      sliceMass z p k * mixture (G k).w (G k).Q x =
      if z x=k then p x else 0 := by
    rw [Generator.output]
    by_cases hk : 0<sliceMass z p k
    · simp only [if_pos hk]
      exact slice_times_conditional z p hp k x
    · have hz := le_antisymm (le_of_not_gt hk) (slice_nonneg z p hp k)
      rw [hz,zero_mul]
      exact (slice_zero_atom z p hp k hz x).symm
  have hout : mixture w Q=p := by
    funext x
    unfold mixture
    dsimp [w,Q,T]
    rw [Fintype.sum_sigma' (fun (k : Z) (t : Fin (G k).n)=>
      (sliceMass z p k*(G k).w t)*(G k).Q t x)]
    simp only [mul_assoc,←Finset.mul_sum]
    change (∑ k,sliceMass z p k*mixture (G k).w (G k).Q x)=p x
    simp_rw [hrow]
    simp
  have hsum : (∑ t,w t*entropy (Q t)) =
      ∑ k,sliceMass z p k*(∑ t,(G k).w t*entropy ((G k).Q t)) := by
    dsimp [w,Q,T]
    rw [Fintype.sum_sigma' (fun (k : Z) (t : Fin (G k).n)=>
      (sliceMass z p k*(G k).w t)*entropy ((G k).Q t))]
    simp only [mul_assoc,Finset.mul_sum]
  have hE : (∑ k,sliceMass z p k*
      entropy (if 0<sliceMass z p k then conditionalMass z p k else point x0)) =
      ∑ k,sliceMass z p k*entropy (conditionalMass z p k) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : 0<sliceMass z p k
    · simp [hk]
    · rw [show sliceMass z p k=0 from le_antisymm (le_of_not_gt hk) (slice_nonneg z p hp k)]
      simp
  have hcost : generatorInfo w Q=entropy (sliceMass z p)+
      ∑ k,sliceMass z p k*(G k).cost := by
    unfold generatorInfo
    rw [hout,hsum,entropy_coarsening z p hp]
    simp only [Generator.cost,generatorInfo,Generator.output,mul_sub,Finset.sum_sub_distrib]
    rw [hE]
    ring
  obtain ⟨H,hH⟩ := finite_generator_of_mixture ProductLaw p w Q hw0 hw1
    (fun t x=>(G t.1).Q_nonneg t.2 x) (fun t=>(G t.1).Q_total t.2)
    (fun t=>(G t.1).Q_allowed t.2) hout
  exact ⟨H,hH.trans hcost⟩

/-- Exact common-label Wyner split at the infimum. Unlike the
uniform-fiber case, the residual conditional generation cost need
not be zero. All zero cells are permitted. -/
theorem wyner_common_split {Z : Type} [Fintype Z] [DecidableEq Z]
    (p : Plant X → ℝ) (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (z : Plant X → Z)
    (hmove : ∀ x y,0<p x → 0<p y → (∃ i,∀ j,j≠i → x j=y j) → z x=z y) :
    wyner p=entropy (sliceMass z p)+conditionalWyner z p := by
  classical
  apply le_antisymm
  · by_contra! h
    let δ := (wyner p-(entropy (sliceMass z p)+conditionalWyner z p))/2
    have hδ : 0<δ := by dsimp [δ]; linarith
    have hne : ∃ x : Plant X,0<p x := by
      by_contra! hh
      have he : (∑ x,p x)≤0 := Finset.sum_nonpos fun x _=>hh x
      rw [hp1] at he
      norm_num at he
    obtain ⟨x0,hx0⟩ := hne
    have hex : ∀ k,∃ G : Generator ProductLaw
        (if 0<sliceMass z p k then conditionalMass z p k else point x0),
        sliceMass z p k*G.cost ≤ sliceMass z p k*(wyner (conditionalMass z p k)+δ) := by
      intro k
      by_cases hk : 0<sliceMass z p k
      · rw [if_pos hk]
        obtain ⟨G,hG⟩ := approximate_generator _ (conditional_nonneg z p hp k)
          (conditional_total z p k hk.ne') δ hδ
        exact ⟨G,mul_le_mul_of_nonneg_left hG.le hk.le⟩
      · rw [if_neg hk]
        obtain ⟨G,hG⟩ := point_generator (point x0)
          (by intro x; simp [point]; split_ifs <;> norm_num) (by simp [point])
        refine ⟨G,?_⟩
        rw [show sliceMass z p k=0 from le_antisymm (le_of_not_gt hk) (slice_nonneg z p hp k)]
        simp
    choose G hG using hex
    obtain ⟨H,hH⟩ := assemble_positive_generators p hp hp1 z x0 G
    have hs := Finset.sum_le_sum (fun k (_ : k∈Finset.univ)=>hG k)
    have ht : (∑ k,sliceMass z p k*(wyner (conditionalMass z p k)+δ)) =
        conditionalWyner z p+δ := by
      simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,slice_mass_total,hp1,one_mul]
      rfl
    rw [ht] at hs
    have hu := wyner_lower_of_generator p H
    rw [hH] at hu
    dsimp [δ] at hs
    linarith
  · unfold wyner
    apply le_csInf
    · obtain ⟨G,hG⟩ := point_generator p hp hp1
      exact ⟨G.cost,G,rfl⟩
    · rintro v ⟨G,rfl⟩
      obtain ⟨c,hc⟩ := common_on_product_rows p z hmove G
      have hl := common_component_law z c G.w G.Q G.Q_total hc
      rw [G.output] at hl
      have hcost := fixed_generator_component_split z c G.w G.Q
        G.w_nonneg G.Q_nonneg G.Q_total hc
      change G.cost = _ at hcost
      rw [←hl] at hcost
      unfold conditionalWyner
      rw [hcost]
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : 0<sliceMass z p k
      · exact mul_le_mul_of_nonneg_left
          (wyner_lower_of_generator _ (restrictGenerator ProductLaw p z G c hc k hk)) hk.le
      · rw [show sliceMass z p k=0 from le_antisymm (le_of_not_gt hk) (slice_nonneg z p hp k)]
        simp

/-- Fiberwise form of the arbitrary-prior conditional coset identity,
including conditioning on arbitrary supported observation labels. -/
theorem conditional_wyner_common_split {Z Y : Type}
    [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    (p : Plant X → ℝ) (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (y : Plant X → Y) (z : Plant X → Z)
    (hmove : ∀ x x',y x=y x' → 0<p x → 0<p x' →
      (∃ i,∀ j,j≠i → x j=x' j) → z x=z x') :
    conditionalWyner y p =
      ∑ k,sliceMass y p k*(entropy (sliceMass z (conditionalMass y p k))+
        conditionalWyner z (conditionalMass y p k)) := by
  classical
  unfold conditionalWyner
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : sliceMass y p k=0
  · simp [hk]
  · congr 1
    apply wyner_common_split _ (conditional_nonneg y p hp k) (conditional_total y p k hk) z
    intro x x' hx hx' hm
    have hpos : 0<sliceMass y p k := lt_of_le_of_ne (slice_nonneg y p hp k) (Ne.symm hk)
    have support (s : Plant X) (hs : 0<conditionalMass y p k s) :
        y s=k ∧ 0<p s := by
      unfold conditionalMass at hs
      by_cases he : y s=k
      · exact ⟨he,(div_pos_iff_of_pos_right hpos).mp (by simpa [he] using hs)⟩
      · simp [he] at hs
    exact hmove x x' ((support x hx).1.trans (support x' hx').1.symm)
      (support x hx).2 (support x' hx').2 hm

section Linear
variable {K : Type} [Field K]
variable [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
variable [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]
variable {A : Type} (C : DualTuple K X)
variable (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X)
variable [Fintype (predictRows C M →ₗ[K] K)] [DecidableEq (predictRows C M →ₗ[K] K)]
variable [∀ i,Fintype (localRows C M i →ₗ[K] K)] [∀ i,DecidableEq (localRows C M i →ₗ[K] K)]

/-- Actual predictive-label cosets: equality of all local labels is
precisely membership of the difference in the product annihilator. -/
theorem private_coset_iff (x x' : Plant X) :
    (∀ i,rowEvalMap (localRows C M i) (x i)=rowEvalMap (localRows C M i) (x' i)) ↔
    ∀ i,x i-x' i∈nullRows (localRows C M i) := by
  exact forall_congr' (fun i=>rowEval_eq_iff _ _ _)

/-- The arbitrary-prior affine-fiber decomposition in Section 7. It
does not assume independent inputs, uniformity, or product conditionals. -/
theorem predictive_arbitrary_prior_split (p : Plant X → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1) :
    let y := fun x : Plant X=>rowEvalMap (predictRows C M) x
    let z := fun x : Plant X=>fun i=>rowEvalMap (localRows C M i) (x i)
    conditionalWyner y p=
      ∑ k,sliceMass y p k*(entropy (sliceMass z (conditionalMass y p k))+
        conditionalWyner z (conditionalMass y p k)) := by
  dsimp only
  apply conditional_wyner_common_split _ hp hp1
  intro x x' hy hx hx' hm
  obtain ⟨i,hi⟩ := hm
  exact funext (local_label_single_move C M (0 : A → Plant X) x x' hy i hi)

end Linear
end
end Nightfall.GSP.Information
