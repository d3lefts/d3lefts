import GSPProductKernel
import GSPFano
import GSPRectangle

namespace Nightfall.GSP.Relabel

open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.Fano
open scoped BigOperators

section DataProcessing

variable {T U W : Type} [Fintype T] [Fintype U] [Fintype W] [DecidableEq U]

theorem push_mixture (f : T → U) (w : W → ℝ) (Q : W → T → ℝ) :
    sliceMass f (mixture w Q)=mixture w (fun t => sliceMass f (Q t)) := by
  classical
  funext u
  unfold sliceMass mixture
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : f x=u <;> simp [h]

/-- Data processing for a deterministic finite label map, with
arbitrary finite latent cardinality and zero-weight components. -/
theorem generator_data_processing (f : T → U) (w : W → ℝ) (Q : W → T → ℝ)
    (hw : ∀ t,0≤w t) (hw1 : ∑ t,w t=1)
    (hQ : ∀ t x,0≤Q t x) (hQ1 : ∀ t,∑ x,Q t x=1) :
    generatorInfo w (fun t => sliceMass f (Q t))≤generatorInfo w Q := by
  classical
  let p := mixture w Q
  have hp : ∀ x,0≤p x := fun x =>
    Finset.sum_nonneg (fun t _ => mul_nonneg (hw t) (hQ t x))
  have hmix := push_mixture f w Q
  have hchain := entropy_coarsening f p hp
  have hrows : ∀ t,entropy (Q t)=entropy (sliceMass f (Q t))+
      ∑ u,sliceMass f (Q t) u*entropy (conditionalMass f (Q t) u) :=
    fun t => entropy_coarsening f (Q t) (hQ t)
  have hcond (u : U) :
      (∑ t,w t*sliceMass f (Q t) u*entropy (conditionalMass f (Q t) u))≤
        sliceMass f p u*entropy (conditionalMass f p u) := by
    have hm : ∑ t,w t*sliceMass f (Q t) u=sliceMass f p u :=
      (congrFun hmix u).symm
    by_cases hz : sliceMass f p u=0
    · have hzero : ∀ t,w t*sliceMass f (Q t) u=0 := by
        intro t
        have hle : w t*sliceMass f (Q t) u≤∑ t,w t*sliceMass f (Q t) u :=
          Finset.single_le_sum (fun t _ => mul_nonneg (hw t) (slice_nonneg f (Q t) (hQ t) u))
            (Finset.mem_univ t)
        rw [hm,hz] at hle
        exact le_antisymm hle (mul_nonneg (hw t) (slice_nonneg f (Q t) (hQ t) u))
      simp [hz,hzero]
    · let a : W → ℝ := fun t => w t*sliceMass f (Q t) u/sliceMass f p u
      have hpos : 0<sliceMass f p u := lt_of_le_of_ne (slice_nonneg f p hp u) (Ne.symm hz)
      have ha : ∀ t,0≤a t := fun t =>
        div_nonneg (mul_nonneg (hw t) (slice_nonneg f (Q t) (hQ t) u)) hpos.le
      have ha1 : ∑ t,a t=1 := by
        unfold a
        rw [←Finset.sum_div,hm,div_self hz]
      have he : mixture a (fun t => conditionalMass f (Q t) u)=conditionalMass f p u := by
        funext x
        unfold mixture a
        have hterm (t : W) :
            w t*sliceMass f (Q t) u/sliceMass f p u * conditionalMass f (Q t) u x =
            w t*(if f x=u then Q t x else 0)/sliceMass f p u := by
          rw [div_mul_eq_mul_div, mul_assoc, slice_times_conditional f (Q t) (hQ t)]
        simp_rw [hterm]
        rw [←Finset.sum_div]
        unfold conditionalMass p mixture
        split_ifs <;> simp
      have hj := entropy_mixture_concave a (fun t => conditionalMass f (Q t) u)
        ha ha1 (fun t => conditional_nonneg f (Q t) (hQ t) u)
      rw [he] at hj
      have hj' := mul_le_mul_of_nonneg_left hj hpos.le
      rw [Finset.mul_sum] at hj'
      have hterm (t : W) : sliceMass f p u*(a t*entropy (conditionalMass f (Q t) u)) =
          w t*sliceMass f (Q t) u*entropy (conditionalMass f (Q t) u) := by
        unfold a
        field_simp [hz] <;> ring
      simp_rw [hterm] at hj'
      exact hj'
  unfold generatorInfo
  rw [←hmix]
  change entropy (sliceMass f p)-_≤entropy p-_
  rw [hchain]
  simp_rw [hrows,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  have hsum := Finset.sum_le_sum (fun u (_ : u∈Finset.univ) => hcond u)
  rw [Finset.sum_comm] at hsum
  simp_rw [mul_assoc] at hsum
  linarith

end DataProcessing

section Local
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X Z : I → Type}
  [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]

def labels (z : (i : I) → X i → Z i) (x : Plant X) : Plant Z :=
  fun i => z i (x i)

theorem push_product (z : (i : I) → X i → Z i) (q : Plant X → ℝ)
    (hq : ProductLaw q) : ProductLaw (sliceMass (labels z) q) := by
  obtain ⟨p,hp,hp1,rfl⟩ := hq
  refine ⟨fun i => sliceMass (z i) (p i),
    fun i => slice_nonneg (z i) (p i) (hp i),?_,separate_label_law p z⟩
  intro i
  exact (slice_mass_total (z i) (p i)).trans (hp1 i)

theorem wyner_push_le (z : (i : I) → X i → Z i) (p : Plant X → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1) :
    wyner (sliceMass (labels z) p)≤wyner p := by
  unfold wyner
  apply le_csInf
  · obtain ⟨G,hG⟩ := point_generator p hp hp1
    exact ⟨G.cost,G,rfl⟩
  · rintro v ⟨G,rfl⟩
    let H : Generator ProductLaw (sliceMass (labels z) p) :=
      { n := G.n
        w := G.w
        Q := fun t => sliceMass (labels z) (G.Q t)
        w_nonneg := G.w_nonneg
        w_total := G.w_total
        Q_nonneg := fun t => slice_nonneg (labels z) (G.Q t) (G.Q_nonneg t)
        Q_total := fun t => (slice_mass_total _ _).trans (G.Q_total t)
        Q_allowed := fun t => push_product z (G.Q t) (G.Q_allowed t)
        output := by rw [←push_mixture,G.output] }
    have h : H.cost≤G.cost :=
      generator_data_processing (labels z) G.w G.Q G.w_nonneg G.w_total G.Q_nonneg G.Q_total
    apply le_trans _ h
    apply csInf_le
    · exact ⟨0,by rintro a ⟨T,rfl⟩; exact generator_nonnegative _ T⟩
    · exact ⟨H,rfl⟩

/-- A local refinement channel is a conditional distribution within
each individual local-label fiber, including a chosen representative
distribution for zero-probability labels. -/
structure RefinementChannel (z : (i : I) → X i → Z i) where
  R : (i : I) → Z i → X i → ℝ
  nonneg : ∀ i k x,0≤R i k x
  total : ∀ i k,∑ x,R i k x=1
  support : ∀ i k x,z i x≠k → R i k x=0

def row {z : (i : I) → X i → Z i} (R : RefinementChannel z) (k : Plant Z) :
    Plant X → ℝ := prodMass (fun i => R.R i (k i))

theorem row_total {z : (i : I) → X i → Z i} (R : RefinementChannel z) (k : Plant Z) :
    ∑ x,row R k x=1 := by
  unfold row
  rw [prodMass_sum]
  simp [R.total]

theorem row_support {z : (i : I) → X i → Z i} (R : RefinementChannel z)
    (k : Plant Z) (x : Plant X) (h : labels z x≠k) :
    row R k x=0 := by
  classical
  have he : ∃ i,z i (x i)≠k i := by
    by_contra! hh
    exact h (funext hh)
  obtain ⟨i,hi⟩ := he
  unfold row prodMass
  exact Finset.prod_eq_zero (Finset.mem_univ i) (R.support i (k i) (x i) hi)

def lift {z : (i : I) → X i → Z i} (R : RefinementChannel z)
    (q : Plant Z → ℝ) (x : Plant X) : ℝ :=
  q (labels z x)*row R (labels z x) x

theorem lift_product {z : (i : I) → X i → Z i} (R : RefinementChannel z)
    (q : Plant Z → ℝ) (hq : ProductLaw q) : ProductLaw (lift R q) := by
  classical
  obtain ⟨p,hp,hp1,rfl⟩ := hq
  let p' : (i : I) → X i → ℝ := fun i x => p i (z i x)*R.R i (z i x) x
  refine ⟨p',fun i x => mul_nonneg (hp i _) (R.nonneg i _ _),?_,?_⟩
  · intro i
    have hterm (x : X i) : p' i x=∑ k,p i k*R.R i k x := by
      have hzero : ∀ k≠z i x,p i k*R.R i k x=0 := by
        intro k hk
        rw [R.support i k x (Ne.symm hk),mul_zero]
      rw [Finset.sum_eq_single (z i x)]
      · intro k hk hne; exact hzero k hne
      · simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,R.total,mul_one]
    exact hp1 i
  · funext x
    unfold lift row prodMass
    rw [Finset.prod_mul_distrib]
    rfl

theorem lift_push {z : (i : I) → X i → Z i} (R : RefinementChannel z)
    (q : Plant Z → ℝ) : sliceMass (labels z) (lift R q)=q := by
  classical
  funext k
  unfold sliceMass lift
  have he (x : Plant X) :
      (if labels z x=k then q (labels z x)*row R (labels z x) x else 0)=
        q k*row R k x := by
    by_cases h : labels z x=k
    · simp [h]
    · rw [if_neg h,row_support R k x h,mul_zero]
  simp_rw [he,←Finset.mul_sum,row_total,mul_one]

theorem lift_mixture {W : Type} [Fintype W]
    {z : (i : I) → X i → Z i} (R : RefinementChannel z)
    (w : W → ℝ) (Q : W → Plant Z → ℝ) :
    lift R (mixture w Q)=mixture w (fun t => lift R (Q t)) := by
  funext x
  unfold lift mixture
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  ring

/-- Lifting a label law adds the conditional entropy of the same
refinement channel, linearly in the label probabilities. -/
theorem lift_entropy {z : (i : I) → X i → Z i} (R : RefinementChannel z)
    (q : Plant Z → ℝ) (hq : ∀ k,0≤q k) :
    entropy (lift R q)=entropy q+∑ k,q k*entropy (row R k) := by
  classical
  have hp : ∀ x,0≤lift R q x := by
    intro x
    apply mul_nonneg (hq _)
    exact Finset.prod_nonneg (fun i _ => R.nonneg i _ _)
  rw [entropy_coarsening (labels z) (lift R q) hp,lift_push]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : q k=0
  · simp [h]
  · have he : conditionalMass (labels z) (lift R q) k=row R k := by
      funext x
      unfold conditionalMass
      rw [lift_push]
      by_cases hx : labels z x=k
      · simp only [hx,if_true,lift]
        field_simp [h]
      · rw [if_neg hx,row_support R k x hx,zero_div]
    rw [he]

theorem lift_cost {W : Type} [Fintype W]
    {z : (i : I) → X i → Z i} (R : RefinementChannel z)
    (w : W → ℝ) (Q : W → Plant Z → ℝ) (hw : ∀ t,0≤w t)
    (hQ : ∀ t k,0≤Q t k) :
    generatorInfo w (fun t => lift R (Q t))=generatorInfo w Q := by
  unfold generatorInfo
  have hm : ∀ k, 0 ≤ mixture w Q k := fun k =>
    Finset.sum_nonneg (fun t _ => mul_nonneg (hw t) (hQ t k))
  rw [←lift_mixture,lift_entropy R (mixture w Q) hm]
  simp_rw [lift_entropy R _ (hQ _),mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  have he : (∑ k,mixture w Q k*entropy (row R k))=
      ∑ t,∑ k,w t*(Q t k*entropy (row R k)) := by
    unfold mixture
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [he]
  ring

/-- Exact operational equivalence of Wyner optimizations under local
label refinement. Both inequalities optimize over the actual finite
product generators. The channel is not allowed to correlate the
refined local inputs. -/
theorem wyner_lift_eq {z : (i : I) → X i → Z i} (R : RefinementChannel z)
    (q : Plant Z → ℝ) (hq : ∀ k,0≤q k) (hq1 : ∑ k,q k=1) :
    wyner (lift R q)=wyner q := by
  have hp : ∀ x,0≤lift R q x := fun x =>
    mul_nonneg (hq _) (Finset.prod_nonneg (fun i _ => R.nonneg i _ _))
  have hp1 : ∑ x,lift R q x=1 := by
    rw [←slice_mass_total (labels z),lift_push,hq1]
  apply le_antisymm
  · unfold wyner
    apply le_csInf
    · obtain ⟨G,hG⟩ := point_generator q hq hq1
      exact ⟨G.cost,G,rfl⟩
    · rintro v ⟨G,rfl⟩
      have hallowed : ∀ t,ProductLaw (lift R (G.Q t)) :=
        fun t => lift_product R _ (G.Q_allowed t)
      have hnorm : ∀ t,∑ x,lift R (G.Q t) x=1 := by
        intro t
        rw [←slice_mass_total (labels z),lift_push,G.Q_total]
      let H : Generator ProductLaw (lift R q) :=
        { n := G.n
          w := G.w
          Q := fun t => lift R (G.Q t)
          w_nonneg := G.w_nonneg
          w_total := G.w_total
          Q_nonneg := fun t x => mul_nonneg (G.Q_nonneg t _)
            (Finset.prod_nonneg (fun i _ => R.nonneg i _ _))
          Q_total := hnorm
          Q_allowed := hallowed
          output := by rw [←lift_mixture,G.output] }
      have he : H.cost=G.cost := lift_cost R G.w G.Q G.w_nonneg G.Q_nonneg
      rw [←he]
      apply csInf_le
      · exact ⟨0,by rintro a ⟨T,rfl⟩; exact generator_nonnegative _ T⟩
      · exact ⟨H,rfl⟩
  · have h := wyner_push_le z (lift R q) hp hp1
    rw [show labels z=labels z from rfl,lift_push] at h
    exact h

/-- Independent original laws provide the refinement channel without
any full-support assumption. For a zero-mass label choose a representative
point; it has zero mixture weight in the actual source. -/
noncomputable def independentRefinement
    (z : (i : I) → X i → Z i) (hz : ∀ i,Function.Surjective (z i))
    (p : (i : I) → X i → ℝ) (hp : ∀ i x,0≤p i x) :
    RefinementChannel z where
  R i k x := if h : 0<sliceMass (z i) (p i) k then conditionalMass (z i) (p i) k x
    else if x=Classical.choose (hz i k) then 1 else 0
  nonneg := by
    intro i k x
    split
    · exact conditional_nonneg (z i) (p i) (hp i) k x
    · split_ifs <;> norm_num
  total := by
    intro i k
    by_cases h : 0<sliceMass (z i) (p i) k
    · simp [h,conditional_total _ _ _ h.ne']
    · simp [h]
  support := by
    intro i k x hx
    by_cases h : 0<sliceMass (z i) (p i) k
    · simp [h,conditionalMass,hx]
    · have he : x≠Classical.choose (hz i k) := by
        intro he
        exact hx (he ▸ Classical.choose_spec (hz i k))
      simp [h,he]

theorem refinement_local_reconstruct
    (z : (i : I) → X i → Z i) (hz : ∀ i,Function.Surjective (z i))
    (p : (i : I) → X i → ℝ) (hp : ∀ i x,0≤p i x) (i : I) (x : X i) :
    sliceMass (z i) (p i) (z i x) *
      (independentRefinement z hz p hp).R i (z i x) x=p i x := by
  by_cases h : 0<sliceMass (z i) (p i) (z i x)
  · simpa [independentRefinement,h] using slice_times_conditional (z i) (p i) (hp i) (z i x) x
  · have he : sliceMass (z i) (p i) (z i x)=0 :=
      le_antisymm (le_of_not_gt h) (slice_nonneg _ _ (hp i) _)
    rw [he,zero_mul]
    simpa using (slice_zero_atom (z i) (p i) (hp i) (z i x) he x).symm

theorem independent_reconstruct
    (z : (i : I) → X i → Z i) (hz : ∀ i,Function.Surjective (z i))
    (p : (i : I) → X i → ℝ) (hp : ∀ i x,0≤p i x) :
    lift (independentRefinement z hz p hp) (sliceMass (labels z) (prodMass p))=prodMass p := by
  funext x
  unfold lift row
  change sliceMass (fun x i => z i (x i)) (prodMass p) (labels z x) * _ = _
  rw [separate_label_law]
  unfold prodMass
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  exact refinement_local_reconstruct z hz p hp i (x i)

/-- Complete conditional local-label equivalence from independent
original inputs, the main equality in Theorem 7.2. -/
theorem conditional_wyner_label_eq {Y : Type} [Fintype Y] [DecidableEq Y]
    (z : (i : I) → X i → Z i) (hz : ∀ i,Function.Surjective (z i))
    (p : (i : I) → X i → ℝ) (hp : ∀ i x,0≤p i x) (hp1 : ∀ i,∑ x,p i x=1)
    (f : Plant Z → Y) :
    conditionalWyner (f∘labels z) (prodMass p)=
      conditionalWyner f (sliceMass (labels z) (prodMass p)) := by
  classical
  let R := independentRefinement z hz p hp
  let q := sliceMass (labels z) (prodMass p)
  have hp' : ∀ x,0≤prodMass p x := fun x => Finset.prod_nonneg (fun i _ => hp i (x i))
  have hq : ∀ k,0≤q k := slice_nonneg _ _ hp'
  have he : prodMass p=lift R q := (independent_reconstruct z hz p hp).symm
  unfold conditionalWyner
  rw [←slice_composition (labels z) f (prodMass p)]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases h : sliceMass f q y=0
  · simp [q,h]
  · congr 1
    have hcond : conditionalMass (f∘labels z) (prodMass p) y =
        lift R (conditionalMass f q y) := by
      funext x
      unfold conditionalMass
      rw [←slice_composition (labels z) f (prodMass p)]
      unfold lift
      rw [he]
      rw [lift_push]
      by_cases hx : f (labels z x)=y
      · simp only [Function.comp_def,hx,if_true,lift]
        ring
      · simp [Function.comp_def,hx]
    rw [hcond,wyner_lift_eq R _ (conditional_nonneg f q hq y)
      (conditional_total f q y h)]

end Local

end Nightfall.GSP.Relabel
