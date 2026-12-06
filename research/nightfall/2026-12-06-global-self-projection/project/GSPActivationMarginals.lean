import GSPActivationProbability

namespace Nightfall.GSP.Activation

open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.AffineInformation
noncomputable section

section JointFiber
variable {S H T : Type} [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype H] [DecidableEq H] [Fintype T] [DecidableEq T]

def jointFiberSet (h : S → H) (f : S → T) (y : H) (t : T) : Finset S :=
  Finset.univ.filter (fun s => h s=y ∧ f s=t)

def targetSet (h : S → H) (f : S → T) (y : H) : Finset T :=
  (fiberSet h y).image f

theorem jointFiber_card (h : S → H) (f : S → T) (y : H) (t : T) :
    (jointFiberSet h f y t).card=Nat.card {s : S // h s=y ∧ f s=t} := by
  let e : ↥(jointFiberSet h f y t) ≃ {s : S // h s=y ∧ f s=t} :=
    { toFun := fun s => ⟨s.val,(Finset.mem_filter.mp s.property).2⟩
      invFun := fun s => ⟨s.val,by simp [jointFiberSet,s.property]⟩
      left_inv := by intro s; rfl
      right_inv := by intro s; rfl }
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card]
  simp

theorem targetSet_mem (h : S → H) (f : S → T) (y : H) (t : T) :
    t∈targetSet h f y ↔ ∃ s,h s=y ∧ f s=t := by
  unfold targetSet fiberSet
  simp

theorem projected_posterior_mass (h : S → H) (f : S → T)
    (y : H) (hy : 0< fiberCard h y) (t : T) :
    sliceMass f (conditionalMass h (uniform S) y) t=
      ((jointFiberSet h f y t).card:ℝ)/fiberCard h y := by
  classical
  unfold sliceMass
  simp_rw [posterior_uniform h y hy]
  have he (s : S) :
      (if f s=t then (if h s=y then (fiberCard h y:ℝ)⁻¹ else 0) else 0)=
        if h s=y ∧ f s=t then (fiberCard h y:ℝ)⁻¹ else 0 := by
    by_cases h1 : h s=y <;> by_cases h2 : f s=t <;> simp [h1,h2]
  simp_rw [he]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rfl

theorem sum_jointFiber_card (h : S → H) (f : S → T) (y : H) :
    ∑ t,(jointFiberSet h f y t).card=fiberCard h y := by
  classical
  have he (t : T) : (jointFiberSet h f y t).card=
      ∑ s : S,if h s=y ∧ f s=t then 1 else 0 := by
    rw [jointFiberSet,Finset.card_filter]
  simp_rw [he]
  rw [Finset.sum_comm]
  have he' (s : S) : (∑ t : T,if h s=y ∧ f s=t then (1:ℕ) else 0)=
      if h s=y then 1 else 0 := by by_cases hs : h s=y <;> simp [hs]
  simp_rw [he']
  rw [fiberCard,fiberSet,Finset.card_filter]

/-- Constant nonzero multiplicity of a projection fiber proves
uniformity of the projected posterior and its exact support entropy. -/
theorem projected_uniform (h : S → H) (f : S → T) (y : H)
    (hy : 0< fiberCard h y) (m : ℕ) (hm : 0< m)
    (hconst : ∀ t∈targetSet h f y,(jointFiberSet h f y t).card=m) :
    (∀ t,sliceMass f (conditionalMass h (uniform S) y) t=
      if t∈targetSet h f y then ((targetSet h f y).card:ℝ)⁻¹ else 0) ∧
    (targetSet h f y).card*m=fiberCard h y := by
  classical
  have hzero : ∀ t∉targetSet h f y,(jointFiberSet h f y t).card=0 := by
    intro t ht
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    exact ht ((targetSet_mem h f y t).mpr ⟨s,(Finset.mem_filter.mp hs).2⟩)
  have hsum := sum_jointFiber_card h f y
  have he : (∑ t,(jointFiberSet h f y t).card)=(targetSet h f y).card*m := by
    rw [←Finset.sum_subset (Finset.subset_univ (targetSet h f y))
      (fun t _ ht => hzero t ht)]
    rw [Finset.sum_congr rfl hconst]
    simp
  rw [he] at hsum
  refine ⟨?_,hsum⟩
  intro t
  rw [projected_posterior_mass h f y hy]
  by_cases ht : t∈targetSet h f y
  · rw [hconst t ht,if_pos ht,←hsum,Nat.cast_mul]
    have hM : (m:ℝ)≠0 := by positivity
    have hN : ((targetSet h f y).card:ℝ)≠0 := by
      have := Finset.card_pos.mpr ⟨t,ht⟩
      positivity
    field_simp [hM,hN]
  · rw [hzero t ht,if_neg ht,Nat.cast_zero,zero_div]

theorem entropy_on_uniform_support (S : Finset T) (hS : 0< S.card) :
    entropy (fun t : T => if t∈S then (S.card:ℝ)⁻¹ else 0)=Real.log S.card := by
  classical
  unfold entropy
  simp only [apply_ite Real.negMulLog,Real.negMulLog_zero]
  rw [←Finset.sum_filter]
  have he : Finset.univ.filter (fun t : T => t∈S)=S := by ext t; simp
  rw [he,Finset.sum_const,nsmul_eq_mul]
  unfold Real.negMulLog
  rw [Real.log_inv]
  have hn : (S.card:ℝ)≠0 := by positivity
  field_simp [hn] <;> ring

def targetSuccess (h : S → H) (f : S → T) (guess : H → T) : ℝ :=
  ∑ s,uniform S s*(if f s=guess (h s) then 1 else 0)

theorem target_success_disintegrate (h : S → H) (f : S → T) (guess : H → T) :
    targetSuccess h f guess=
      ∑ y,sliceMass h (uniform S) y*
        sliceMass f (conditionalMass h (uniform S) y) (guess y) := by
  classical
  unfold targetSuccess sliceMass
  -- Keep the outer history marginal as a slice until cancellation.
  change (∑ s,uniform S s*(if f s=guess (h s) then 1 else 0))=
    ∑ y,sliceMass h (uniform S) y*
      ∑ s,if f s=guess y then conditionalMass h (uniform S) y s else 0
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  simp_rw [slice_times_conditional h (uniform S) (uniform_nonnegative S)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_eq_single (h s)]
  · simp [mul_ite]
  · intro y hy hne; simp [Ne.symm hne]
  · simp

end JointFiber

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The microscopic projection of the causal posterior fiber is a
translate of the image of the actual kernel under kernelMicro. -/
theorem causal_micro_set_iff (σ : I ≃ I) (head : I) (π : List F → Action)
    (τ : ℕ) (z : State I) (x : I → F) :
    x∈targetSet (history σ head π τ) State.x (history σ head π τ z) ↔
    x-z.x∈LinearMap.range
      (kernelMicro (Dmap σ head (recordedAction σ head π z) τ)) := by
  rw [targetSet_mem]
  let e := causalKernelEquiv σ head π z τ
  constructor
  · rintro ⟨s,hs,rfl⟩
    let v := e ⟨s,(history_eq_iff σ head π τ s z).mp hs⟩
    exact ⟨v,rfl⟩
  · rintro ⟨v,hv⟩
    let s := e.symm v
    refine ⟨s.val,(history_eq_iff σ head π τ s.val z).mpr s.property,?_⟩
    have he : s.val.x=z.x+kernelMicro _ v := by
      funext i
      change v.val (.inr i)+z.x i=z.x i+v.val (.inr i)
      ring
    rw [he,hv]
    abel

noncomputable def causalMicroEquiv (σ : I ≃ I) (head : I) (π : List F → Action)
    (τ : ℕ) (z : State I) :
    LinearMap.range (kernelMicro (Dmap σ head (recordedAction σ head π z) τ)) ≃
      ↥(targetSet (history σ head π τ) State.x (history σ head π τ z)) where
  toFun v := ⟨v.val+z.x,(causal_micro_set_iff σ head π τ z _).mpr
    (by rw [add_sub_cancel_right]; exact v.property)⟩
  invFun x := ⟨x.val-z.x,(causal_micro_set_iff σ head π τ z _).mp x.property⟩
  left_inv v := by apply Subtype.ext; exact add_sub_cancel_right _ _
  right_inv x := by apply Subtype.ext; exact sub_add_cancel _ _

theorem causal_micro_card (σ : I ≃ I) (head : I) (π : List F → Action)
    (τ : ℕ) (z : State I) :
    (targetSet (history σ head π τ) State.x (history σ head π τ z)).card=
      2^(Fintype.card I+
        Module.finrank F (LinearMap.range (branchDmap σ head (recordedAction σ head π z) τ))-
        rowMatrixRank σ head (recordedAction σ head π z) τ) := by
  rw [←Fintype.card_coe,←Nat.card_eq_fintype_card,
    ←Nat.card_congr (causalMicroEquiv σ head π τ z)]
  exact projected_card_laws _

/-- Each feasible projected microscopic register has the same exact
branch multiplicity. This transports the kernel projection fiber to
the original plant, rather than assigning a free branch bit by hand. -/
theorem causal_branch_card (σ : I ≃ I) (head : I) (π : List F → Action)
    (τ : ℕ) (z : State I) (x : I → F)
    (hx : x∈targetSet (history σ head π τ) State.x (history σ head π τ z)) :
    (jointFiberSet (history σ head π τ) State.x (history σ head π τ z) x).card=
      2^(2-Module.finrank F (LinearMap.range
        (branchDmap σ head (recordedAction σ head π z) τ))) := by
  classical
  let D := Dmap σ head (recordedAction σ head π z) τ
  let e := causalKernelEquiv σ head π z τ
  obtain ⟨v,hv⟩ := (causal_micro_set_iff σ head π τ z x).mp hx
  rw [jointFiber_card]
  let f : {s : State I // history σ head π τ s=history σ head π τ z ∧ s.x=x} ≃
      {w : LinearMap.ker D // kernelMicro D w=kernelMicro D v} :=
    { toFun := fun s =>
        ⟨e ⟨s.val,(history_eq_iff _ _ _ _ _ _).mp s.property.1⟩,by
          change s.val.x-z.x=kernelMicro D v
          rw [s.property.2,hv]⟩
      invFun := fun w =>
        let s := e.symm w.val
        ⟨s.val,⟨(history_eq_iff _ _ _ _ _ _).mpr s.property,by
          have he : s.val.x=kernelMicro D w.val+z.x := by rfl
          rw [he,w.property,hv,sub_add_cancel]⟩⟩
      left_inv := by
        intro s
        apply Subtype.ext
        let u : {s : State I // ∀ t≤τ,(policyTraj σ head π s t).1.c=
          (policyTraj σ head π z t).1.c} :=
          ⟨s.val,(history_eq_iff _ _ _ _ _ _).mp s.property.1⟩
        change (e.symm (e u)).val=u.val
        exact congrArg Subtype.val (e.symm_apply_apply u)
      right_inv := by
        intro w
        apply Subtype.ext
        exact e.right_inv w.val }
  rw [Nat.card_congr f,branch_fiber_card]
  rfl

/-- Theorem 8.4 microscopic marginal is uniform on the actual affine
projection, with the exact rank exponent L+r_b-r. -/
theorem full_micro_posterior_entropy (σ : I ≃ I) (head : I)
    (π : List F → Action) (τ : ℕ) (z : State I) :
    entropy (sliceMass State.x (conditionalMass (history σ head π τ)
      (uniform (State I)) (history σ head π τ z))) =
    (Fintype.card I+
      Module.finrank F (LinearMap.range (branchDmap σ head (recordedAction σ head π z) τ))-
      rowMatrixRank σ head (recordedAction σ head π z) τ:ℕ)*Real.log 2 := by
  let h := history σ head π τ
  let S := targetSet h State.x (h z)
  let m := 2^(2-Module.finrank F (LinearMap.range
    (branchDmap σ head (recordedAction σ head π z) τ)))
  have hu := (projected_uniform h State.x (h z) (fiberCard_pos h z) m
    (by dsimp [m]; positivity) (causal_branch_card σ head π τ z)).1
  have he : sliceMass State.x (conditionalMass h (uniform (State I)) (h z))=
    fun t => if t∈S then (S.card:ℝ)⁻¹ else 0 := funext hu
  have hS : 0< S.card := Finset.card_pos.mpr ⟨z.x,
    (targetSet_mem h State.x (h z) z.x).mpr ⟨z,rfl,rfl⟩⟩
  rw [he,entropy_on_uniform_support S hS]
  change Real.log ((targetSet h State.x (h z)).card:ℝ)=_
  rw [causal_micro_card σ head π τ z,Nat.cast_pow,Real.log_pow]
  norm_num

/-- The conditional branch posterior for a feasible microscopic value
is uniform and has exactly 2-r_b bits of entropy. Use the joint
history/microscopic observation, not a separately sampled experiment. -/
theorem full_branch_posterior_entropy (σ : I ≃ I) (head : I)
    (π : List F → Action) (τ : ℕ) (z : State I) (x : I → F)
    (hx : x∈targetSet (history σ head π τ) State.x (history σ head π τ z)) :
    entropy (conditionalMass (fun s : State I => (history σ head π τ s,s.x))
      (uniform (State I)) (history σ head π τ z,x)) =
      (2-Module.finrank F (LinearMap.range
        (branchDmap σ head (recordedAction σ head π z) τ)):ℕ)*Real.log 2 := by
  let h := history σ head π τ
  have he : fiberSet (fun s : State I => (h s,s.x)) (h z,x)=
      jointFiberSet h State.x (h z) x := by
    ext s
    simp [fiberSet,jointFiberSet,Prod.ext_iff]
  have hc : 0< fiberCard (fun s : State I => (h s,s.x)) (h z,x) := by
    obtain ⟨s,hs,hx'⟩ := (targetSet_mem h State.x (h z) x).mp hx
    exact Finset.card_pos.mpr ⟨s,by simp [fiberSet,hs,hx']⟩
  rw [posterior_entropy _ _ hc]
  change Real.log ((fiberSet (fun s : State I => (h s,s.x)) (h z,x)).card:ℝ)=_
  rw [he,causal_branch_card σ head π τ z x hx,Nat.cast_pow,Real.log_pow]
  norm_num

/-- Averages are defined on actual feasible histories. Any choice of
reference state in a history fiber has the same recorded actions. -/
def rankAt (σ : I ≃ I) (head : I) (π : List F → Action)
    (τ : ℕ) (y : Fin (τ+1)→F) : ℕ :=
  rowMatrixRank σ head (recordedAction σ head π
    (representativeGuess (history σ head π τ) y)) τ

theorem full_information_average (σ : I ≃ I) (head : I)
    (π : List F → Action) (τ : ℕ) :
    entropy (uniform (State I)) -
      (∑ y,sliceMass (history σ head π τ) (uniform (State I)) y*
        entropy (conditionalMass (history σ head π τ) (uniform (State I)) y)) =
    (1+∑ y,sliceMass (history σ head π τ) (uniform (State I)) y*
      (rankAt σ head π τ y:ℝ))*Real.log 2 := by
  classical
  let h := history σ head π τ
  let w := sliceMass h (uniform (State I))
  have hw : ∑ y,w y=1 := (slice_mass_total h _).trans (uniform_total _)
  have he : ∀ y,w y*entropy (conditionalMass h (uniform (State I)) y)=
      w y*((Fintype.card I:ℝ)+2-rankAt σ head π τ y)*Real.log 2 := by
    intro y
    by_cases hy : 0< fiberCard h y
    · let z := representativeGuess h y
      have hz : h z=y := representativeGuess_correct h y hy
      rw [←hz]
      have hf := full_posterior_entropy σ head π τ z
      rw [hf]
      have hact : ∀ t≤ τ,recordedAction σ head π (representativeGuess h (h z)) t=
        recordedAction σ head π z t := by
        apply causal_actions_congr σ head π
        apply (history_eq_iff _ _ _ _ _ _).mp
        exact representativeGuess_correct h (h z) (fiberCard_pos h z)
      have hD : Dmap σ head (recordedAction σ head π (representativeGuess h (h z))) τ=
        Dmap σ head (recordedAction σ head π z) τ := by
        apply LinearMap.ext
        intro v
        funext t
        change dot (Drow σ head (recordedAction σ head π (representativeGuess h (h z))) t.val) v =
          dot (Drow σ head (recordedAction σ head π z) t.val) v
        apply congrArg (fun r : Coords I => dot r v)
        funext j
        cases j with
        | inl b => cases b <;> simp [Drow,hact t.val (Nat.le_of_lt t.isLt)]
        | inr i =>
          simp only [Drow]
          apply Finset.sum_congr rfl
          intro l hl
          rw [hact t.val (by have := t.isLt; omega),hact l (by
            have := Finset.mem_range.mp hl; have := t.isLt; omega)]
      unfold rankAt rowMatrixRank
      rw [hD]
      have hb := LinearMap.finrank_range_add_finrank_ker
        (Dmap σ head (recordedAction σ head π z) τ)
      rw [coordinate_dim] at hb
      rw [Nat.cast_sub (by omega),Nat.cast_add]
      ring
    · have hz : fiberCard h y=0 := by omega
      have hwz : w y=0 := by simp [w,history_mass,hz]
      simp [hwz]
  rw [uniform_entropy,state_card,Nat.cast_pow,Real.log_pow]
  change _-(∑ y,w y*entropy (conditionalMass h (uniform (State I)) y))=_
  simp_rw [he,←Finset.sum_mul,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hw,one_mul]
  push_cast
  ring

/-- Theorem 8.4 averaged over a finite independent policy seed. The
uniform plant law is used separately at each seed, so no policy seed
is treated as additional information about the initial plant. -/
theorem full_seed_information_average {R : Type} [Fintype R]
    (σ : I ≃ I) (head : I) (π : R → List F → Action)
    (τ : ℕ) (p : R → ℝ) (hp : ∑ r,p r=1) :
    (∑ r,p r*(entropy (uniform (State I)) -
      ∑ y,sliceMass (history σ head (π r) τ) (uniform (State I)) y *
        entropy (conditionalMass (history σ head (π r) τ)
          (uniform (State I)) y))) =
    (1+∑ r,p r*(∑ y,sliceMass (history σ head (π r) τ)
      (uniform (State I)) y*(rankAt σ head (π r) τ y:ℝ)))*Real.log 2 := by
  classical
  simp_rw [full_information_average σ head, ←mul_assoc]
  rw [←Finset.sum_mul]
  apply congrArg (fun a : ℝ => a * Real.log 2)
  simp_rw [mul_add,mul_one]
  rw [Finset.sum_add_distrib,hp]

/-- Full posterior entropy in field-bit units. -/
theorem full_posterior_bits (σ : I ≃ I) (head : I)
    (π : List F → Action) (τ : ℕ) (z : State I) :
    entropy (conditionalMass (history σ head π τ) (uniform (State I))
      (history σ head π τ z)) / Real.log 2 =
    (Fintype.card I+2-rowMatrixRank σ head (recordedAction σ head π z) τ:ℕ) := by
  rw [full_posterior_entropy]
  exact mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num)))

theorem full_micro_posterior_bits (σ : I ≃ I) (head : I)
    (π : List F → Action) (τ : ℕ) (z : State I) :
    entropy (sliceMass State.x (conditionalMass (history σ head π τ)
      (uniform (State I)) (history σ head π τ z))) / Real.log 2 =
    (Fintype.card I+
      Module.finrank F (LinearMap.range (branchDmap σ head
        (recordedAction σ head π z) τ))-
      rowMatrixRank σ head (recordedAction σ head π z) τ:ℕ) := by
  rw [full_micro_posterior_entropy]
  exact mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num)))

theorem full_branch_posterior_bits (σ : I ≃ I) (head : I)
    (π : List F → Action) (τ : ℕ) (z : State I) (x : I→F)
    (hx : x∈targetSet (history σ head π τ) State.x (history σ head π τ z)) :
    entropy (conditionalMass (fun s : State I => (history σ head π τ s,s.x))
      (uniform (State I)) (history σ head π τ z,x)) / Real.log 2 =
    (2-Module.finrank F (LinearMap.range (branchDmap σ head
      (recordedAction σ head π z) τ)):ℕ) := by
  rw [full_branch_posterior_entropy σ head π τ z x hx]
  exact mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num)))

end

end Nightfall.GSP.Activation
