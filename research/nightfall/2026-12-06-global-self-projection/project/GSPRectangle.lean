import GSPConditional

namespace Nightfall.GSP.Information

open Finset Real Nightfall.GEv6
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

noncomputable def pairRow (x y : Plant X) : Plant X → ℝ :=
  fun t => (point x t+point y t)/2

/-- Uniform distribution on two states differing only at one block is
an actual product law, not just a law with small support. -/
theorem pairRow_product (x y : Plant X) (i : I)
    (hoff : ∀ j,j≠i → x j=y j) :
    ProductLaw (pairRow x y) := by
  classical
  let p : (j : I) → X j → ℝ := fun j a =>
    if j=i then ((if a=x j then 1 else 0)+(if a=y j then 1 else 0))/2
    else if a=x j then 1 else 0
  refine ⟨p,?_,?_,?_⟩
  · intro j a
    unfold p
    split_ifs <;> norm_num
  · intro j
    by_cases hj : j=i
    · simp only [p,hj,ite_true]
      rw [← Finset.sum_div,Finset.sum_add_distrib]
      norm_num
    · simp [p,hj]
  · funext t
    unfold prodMass pairRow point
    by_cases ht : ∀ j,j≠i → t j=x j
    · have hrest : (∏ j∈univ.erase i,p j (t j))=1 := by
        apply Finset.prod_eq_one
        intro j hj
        simp [p,(Finset.mem_erase.mp hj).1,ht j (Finset.mem_erase.mp hj).1]
      rw [←Finset.mul_prod_erase univ (fun j => p j (t j)) (mem_univ i),hrest,mul_one]
      have hx : t=x ↔ t i=x i := by
        constructor
        · intro h; rw [h]
        · intro h; funext j; by_cases hj : j=i
          · subst j; exact h
          · exact ht j hj
      have hy : t=y ↔ t i=y i := by
        constructor
        · intro h; rw [h]
        · intro h; funext j; by_cases hj : j=i
          · subst j; exact h
          · exact (ht j hj).trans (hoff j hj)
      by_cases hxi : t i = x i <;> by_cases hyi : t i = y i <;>
        simp [p,hx.mpr,hx,hyi,hxi,hy]
    · push_neg at ht
      obtain ⟨j,hj,hneq⟩ := ht
      have hx : t≠x := fun h => hneq (congrFun h j)
      have hy : t≠y := fun h => hneq ((congrFun h j).trans (hoff j hj).symm)
      rw [if_neg hx,if_neg hy,zero_add,zero_div]
      symm
      exact Finset.prod_eq_zero (mem_univ j) (by simp [p,hj,hneq])

theorem pairRow_nonneg (x y t : Plant X) : 0≤pairRow x y t := by
  unfold pairRow point
  split_ifs <;> norm_num

theorem pairRow_total (x y : Plant X) : ∑ t,pairRow x y t=1 := by
  classical
  unfold pairRow point
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  norm_num

theorem pairRow_entropy (x y : Plant X) (hne : x≠y) :
    entropy (pairRow x y)=Real.log 2 := by
  classical
  have ht (t : Plant X) :
      Real.negMulLog (pairRow x y t)=
        (if t=x then Real.negMulLog (1/2) else 0)+
        (if t=y then Real.negMulLog (1/2) else 0) := by
    by_cases hx : t=x
    · subst t
      simp [pairRow,point,hne]
    · by_cases hy : t=y
      · subst t
        simp [pairRow,point,hne.symm]
      · simp [pairRow,point,hx,hy]
  unfold entropy
  simp_rw [ht]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',mem_univ,if_true]
  unfold Real.negMulLog
  rw [one_div,Real.log_inv]
  ring

/-- A supported nontrivial one-block pair always strictly improves
the point-mass generator. The residual distribution is constructed
with exact nonnegative weights. -/
theorem rectangle_strict_necessary (p : Plant X → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (x y : Plant X) (hne : x≠y) (hx : 0<p x) (hy : 0<p y)
    (i : I) (hoff : ∀ j,j≠i → x j=y j) :
    wyner p<entropy p := by
  classical
  let α := min (p x) (p y)
  have hα : 0<α := lt_min hx hy
  let r : Plant X → ℝ := fun t => p t-α*pairRow x y t
  have hr : ∀ t,0≤r t := by
    intro t
    by_cases ht : t=x
    · subst t
      have hle : α≤p x := min_le_left _ _
      simp [r,pairRow,point,hne]
      linarith
    · by_cases ht' : t=y
      · subst t
        have hle : α≤p y := min_le_right _ _
        simp [r,pairRow,point,hne.symm]
        linarith
      · simpa [r,pairRow,point,ht,ht'] using hp t
  let w : Option (Plant X) → ℝ
    | none => α
    | some t => r t
  let Q : Option (Plant X) → Plant X → ℝ
    | none => pairRow x y
    | some t => point t
  have hw0 : ∀ t,0≤w t := by intro t; cases t with
    | none => exact hα.le
    | some t => exact hr t
  have hsum : ∑ t,r t=1-α := by
    unfold r
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,hp1,pairRow_total,mul_one]
  have hw1 : ∑ t,w t=1 := by
    rw [Fintype.sum_option]
    change α+∑ t,r t=1
    rw [hsum]
    ring
  have hQ0 : ∀ t z,0≤Q t z := by
    intro t z
    cases t with
    | none => exact pairRow_nonneg x y z
    | some t => change 0≤point t z; unfold point; split_ifs <;> norm_num
  have hQ1 : ∀ t,∑ z,Q t z=1 := by
    intro t
    cases t with
    | none => exact pairRow_total x y
    | some t => simp [Q,point]
  have hA : ∀ t,ProductLaw (Q t) := by
    intro t
    cases t with
    | none => exact pairRow_product x y i hoff
    | some t => exact point_allowed t
  have hout : mixture w Q=p := by
    funext t
    unfold mixture
    rw [Fintype.sum_option]
    change α*pairRow x y t+∑ z,r z*point z t=p t
    simp [point,mul_ite,eq_comm,r]
  obtain ⟨G,hG⟩ := finite_generator_of_mixture ProductLaw p w Q hw0 hw1 hQ0 hQ1 hA hout
  have hc : G.cost=entropy p-α*Real.log 2 := by
    rw [hG]
    unfold generatorInfo
    rw [hout,Fintype.sum_option]
    simp [w,Q,pairRow_entropy x y hne,point_entropy]
  have hle : wyner p≤G.cost := by
    apply csInf_le
    · exact ⟨0,by rintro v ⟨H,rfl⟩; exact generator_nonnegative p H⟩
    · exact ⟨G,rfl⟩
  rw [hc] at hle
  exact hle.trans_lt (sub_lt_self _ (mul_pos hα (Real.log_pos (by norm_num))))

/-- Exact iff on arbitrary finite positive support; this includes
nonuniform and zero-mass inputs. It is the conditional-fiber core
of Theorem 7.2. -/
theorem rectangle_iff (p : Plant X → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1) :
    wyner p=entropy p ↔
      ∀ x y,0<p x → 0<p y → (∃ i,∀ j,j≠i → x j=y j) → x=y := by
  constructor
  · intro h x y hx hy hmove
    by_contra hne
    obtain ⟨i,hi⟩ := hmove
    exact (ne_of_lt (rectangle_strict_necessary p hp hp1 x y hne hx hy i hi)) h
  · exact rectangle_singleton_sufficient p hp hp1

/-- Conditional rectangle criterion for a finite labelled source.
Every positive-mass fiber must satisfy the singleton-rectangle
condition. A strict defect on one positive fiber cannot cancel. -/
theorem conditional_rectangle_iff {Y : Type} [Fintype Y] [DecidableEq Y]
    (p : Plant X → ℝ) (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (f : Plant X → Y) :
    conditionalWyner f p=entropy p-entropy (sliceMass f p) ↔
    ∀ x y,0<p x → 0<p y → f x=f y →
      (∃ i,∀ j,j≠i → x j=y j) → x=y := by
  classical
  have hchain := entropy_coarsening f p hp
  have he : entropy p-entropy (sliceMass f p)=
      ∑ k,sliceMass f p k*entropy (conditionalMass f p k) := by linarith
  rw [he]
  unfold conditionalWyner
  have hbound (k : Y) :
      sliceMass f p k*wyner (conditionalMass f p k)≤
        sliceMass f p k*entropy (conditionalMass f p k) := by
    by_cases hk : sliceMass f p k=0
    · simp [hk]
    · exact mul_le_mul_of_nonneg_left
        (wyner_le_entropy _ (conditional_nonneg f p hp k) (conditional_total f p k hk))
        (slice_nonneg f p hp k)
  constructor
  · intro h x y hx hy hxy hmove
    by_contra hne
    have hk : 0<sliceMass f p (f x) := by
      have hh : p x ≤ sliceMass f p (f x) := by
        unfold sliceMass
        have hl := Finset.single_le_sum
          (f := fun z => if f z = f x then p z else 0)
          (fun z _ => by split_ifs <;> simp [hp]) (mem_univ x)
        simpa using hl
      exact hx.trans_le hh
    have hx' : 0<conditionalMass f p (f x) x := by
      simpa [conditionalMass] using div_pos hx hk
    have hy' : 0<conditionalMass f p (f x) y := by
      simpa [conditionalMass,hxy.symm] using div_pos hy hk
    obtain ⟨i,hi⟩ := hmove
    have hstrict := rectangle_strict_necessary _ (conditional_nonneg f p hp _)
      (conditional_total f p _ hk.ne') x y hne hx' hy' i hi
    have ht := mul_lt_mul_of_pos_left hstrict hk
    have hh := Finset.sum_lt_sum (s := (univ : Finset Y))
      (fun k _ => hbound k) ⟨f x,mem_univ _,ht⟩
    exact (ne_of_lt hh) h
  · intro h
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hzero : sliceMass f p k=0
    · simp [hzero]
    · congr 1
      apply (rectangle_iff _ (conditional_nonneg f p hp k)
        (conditional_total f p k hzero)).mpr
      intro x y hx hy hmove
      have hpos : 0<sliceMass f p k :=
        lt_of_le_of_ne (slice_nonneg f p hp k) (Ne.symm hzero)
      have hsupport (z : Plant X) (hz : 0<conditionalMass f p k z) :
          0<p z ∧ f z=k := by
        unfold conditionalMass at hz
        by_cases h' : f z=k
        · exact ⟨(div_pos_iff_of_pos_right hpos).mp (by simpa [h'] using hz),h'⟩
        · simp [h'] at hz
      obtain ⟨hx0,hxk⟩ := hsupport x hx
      obtain ⟨hy0,hyk⟩ := hsupport y hy
      exact h x y hx0 hy0 (hxk.trans hyk.symm) hmove

end Nightfall.GSP.Information
