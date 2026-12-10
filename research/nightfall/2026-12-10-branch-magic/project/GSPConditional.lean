import GSPInformation

namespace Nightfall.GSP.Information

open Finset Real Nightfall.GEv6
open scoped BigOperators

section Coarsening
variable {T Z Y : Type} [Fintype T] [Fintype Z] [Fintype Y]
  [DecidableEq Z] [DecidableEq Y]

theorem slice_composition (z : T → Z) (f : Z → Y) (p : T → ℝ) :
    sliceMass f (sliceMass z p)=sliceMass (f∘z) p := by
  classical
  funext y
  unfold sliceMass
  calc
    (∑ k : Z, if f k = y then (∑ x : T, if z x = k then p x else 0) else 0) =
        ∑ k : Z, ∑ x : T, if f k = y then (if z x = k then p x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h : f k = y <;> simp [h]
    _ = ∑ x : T, ∑ k : Z, if f k = y then (if z x = k then p x else 0) else 0 :=
      Finset.sum_comm
    _ = ∑ x : T, if (f ∘ z) x = y then p x else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [show (∑ k : Z, if f k = y then (if z x = k then p x else 0) else 0) =
          ∑ k : Z, if k = z x then (if f (z x) = y then p x else 0) else 0 by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases h : k = z x
        · subst k; simp
        · simp [h,Ne.symm h]]
      simp [Function.comp_def]
  
/-- Conditional label law is the pushforward of the conditional input,
with an explicit treatment of zero cells. -/
theorem slice_conditional_composition (z : T → Z) (f : Z → Y) (p : T → ℝ) (y : Y) :
    sliceMass z (conditionalMass (f∘z) p y) =
      conditionalMass f (sliceMass z p) y := by
  classical
  funext k
  change (∑ x : T, if z x = k then conditionalMass (f∘z) p y x else 0) =
    conditionalMass f (sliceMass z p) y k
  have hd := congrFun (slice_composition z f p) y
  change (∑ x : T, if z x = k then
    (if (f∘z) x = y then p x else 0) / sliceMass (f∘z) p y else 0) =
    (if f k = y then sliceMass z p k else 0) / sliceMass f (sliceMass z p) y
  rw [hd]
  calc
    _ = ∑ x : T, (if z x = k then (if (f∘z) x = y then p x else 0) else 0) /
        sliceMass (f∘z) p y := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hz : z x = k <;> simp [hz]
    _ = (if f k = y then sliceMass z p k else 0) / sliceMass (f∘z) p y := by
      rw [← Finset.sum_div]
      congr 1
      unfold sliceMass
      by_cases h : f k = y
      · rw [if_pos h]
        apply Finset.sum_congr rfl
        intro x hx
        by_cases hz : z x = k <;> simp [hz,Function.comp_def,h]
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro x hx
        by_cases hz : z x = k <;> simp [hz,Function.comp_def,h]

theorem nested_conditional (z : T → Z) (f : Z → Y) (p : T → ℝ)
    (y : Y) (k : Z) (hy : 0<sliceMass (f∘z) p y)
    (hk : 0<sliceMass z (conditionalMass (f∘z) p y) k) :
    conditionalMass z (conditionalMass (f∘z) p y) k=conditionalMass z p k := by
  classical
  rw [slice_conditional_composition z f p y] at hk
  have hf : f k=y := by
    by_contra h
    simp [conditionalMass,h] at hk
  have hpk : 0<sliceMass z p k := by
    unfold conditionalMass at hk
    rw [if_pos hf, slice_composition] at hk
    exact (div_pos_iff_of_pos_right hy).mp hk
  funext x
  change (if z x = k then conditionalMass (f∘z) p y x else 0) /
    sliceMass z (conditionalMass (f∘z) p y) k = conditionalMass z p k x
  rw [slice_conditional_composition z f p y]
  unfold conditionalMass
  rw [slice_composition]
  by_cases hx : z x=k
  · simp only [hx,if_true,Function.comp_def,hf]
    have hy' : sliceMass (fun x => f (z x)) p y ≠ 0 := hy.ne'
    field_simp [hy',hpk.ne']
  · simp [hx]

theorem conditional_label_entropy (z : T → Z) (f : Z → Y) (p : T → ℝ)
    (hp : ∀ x,0≤p x) :
    (∑ y,sliceMass (f∘z) p y *
      entropy (sliceMass z (conditionalMass (f∘z) p y))) =
      entropy (sliceMass z p)-entropy (sliceMass (f∘z) p) := by
  simp_rw [slice_conditional_composition]
  have h := entropy_coarsening f (sliceMass z p) (slice_nonneg z p hp)
  rw [slice_composition] at h
  linarith

end Coarsening

section Product
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

/-- General conditional common-information identity once actual
one-block moves in a central fiber preserve the local label. The
hypotheses are support properties and independent local-label
conditionals, not an assumed information identity. -/
theorem conditional_common_label {Z Y : Type} [Fintype Z] [DecidableEq Z]
    [Fintype Y] [DecidableEq Y]
    (p : Plant X → ℝ) (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (z : Plant X → Z) (f : Z → Y)
    (hmove : ∀ x x',0<p x → 0<p x' → f (z x)=f (z x') →
      (∃ i,∀ j,j≠i → x j=x' j) → z x=z x')
    (hproduct : ∀ k,0<sliceMass z p k → ProductLaw (conditionalMass z p k)) :
    conditionalWyner (f∘z) p =
      entropy (sliceMass z p)-entropy (sliceMass (f∘z) p) := by
  classical
  rw [←conditional_label_entropy z f p hp]
  unfold conditionalWyner
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hm : sliceMass (f∘z) p y=0
  · simp [hm]
  · have hpos : 0<sliceMass (f∘z) p y :=
      lt_of_le_of_ne (slice_nonneg _ _ hp _) (Ne.symm hm)
    congr 1
    apply wyner_common_label _ (conditional_nonneg _ _ hp _) (conditional_total _ _ _ hm) z
    · intro x x' hx hx' hdiff
      have support (t : Plant X) (ht : 0<conditionalMass (f∘z) p y t) :
          0<p t ∧ f (z t)=y := by
        unfold conditionalMass at ht
        by_cases h : f (z t)=y
        · exact ⟨(div_pos_iff_of_pos_right hpos).mp (by simpa [Function.comp_def,h] using ht),h⟩
        · simp [Function.comp_def,h] at ht
      obtain ⟨hx0,hxy⟩ := support x hx
      obtain ⟨hx'0,hx'y⟩ := support x' hx'
      exact hmove x x' hx0 hx'0 (hxy.trans hx'y.symm) hdiff
    · intro k hk
      have hpk : 0<sliceMass z p k := by
        rw [slice_conditional_composition] at hk
        unfold conditionalMass at hk
        by_cases h : f k=y
        · rw [if_pos h,slice_composition] at hk
          exact (div_pos_iff_of_pos_right hpos).mp hk
        · simp [h] at hk
      rw [nested_conditional z f p y k hpos hk]
      exact hproduct k hpk

theorem separate_label_law {Z : I → Type}
    [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]
    (p : (i : I) → X i → ℝ) (z : (i : I) → X i → Z i) :
    sliceMass (fun x i => z i (x i)) (prodMass p)=
      prodMass (fun i => sliceMass (z i) (p i)) := by
  classical
  funext k
  let p' : (i : I) → X i → ℝ := fun i x => if z i x=k i then p i x else 0
  have hterm (x : Plant X) :
      (if (fun i => z i (x i))=k then prodMass p x else 0)=prodMass p' x := by
    by_cases h : (fun i => z i (x i))=k
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro i hi
      simp [p',congrFun h i]
    · rw [if_neg h]
      have hn : ∃ i,z i (x i)≠k i := by
        by_contra! hh
        exact h (funext hh)
      obtain ⟨i,hi⟩ := hn
      symm
      exact Finset.prod_eq_zero (mem_univ i) (by simp [p',hi])
  unfold sliceMass prodMass at *
  simp_rw [hterm]
  exact prodMass_sum p'

/-- Independent labels: entropy of a product law is the sum of local
entropies. The calculation expands negMulLog of a finite product and
uses normalized complementary factors. -/
theorem entropy_product (p : (i : I) → X i → ℝ)
    (hp : ∀ i x,0≤p i x) (hp1 : ∀ i,∑ x,p i x=1) :
    entropy (prodMass p)=∑ i,entropy (p i) := by
  classical
  have hlog (S : Finset I) (x : Plant X) :
      negMulLog (∏ i∈S,p i (x i)) =
        ∑ i∈S,negMulLog (p i (x i)) * ∏ j∈S.erase i,p j (x j) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,Real.negMulLog_mul,ih,Finset.sum_insert hi,
        Finset.erase_insert hi,Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro j hj
        have hji : j≠i := fun h => hi (h ▸ hj)
        rw [Finset.erase_insert_of_ne hji.symm,Finset.prod_insert (by simp [hi])]
        ring
  unfold entropy prodMass
  simp_rw [hlog]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  let r : (j : I) → X j → ℝ := fun j a =>
    if j=i then negMulLog (p j a) else p j a
  have hterm (x : Plant X) :
      negMulLog (p i (x i))*∏ j∈(univ : Finset I).erase i,p j (x j) =
        prodMass r x := by
    unfold prodMass
    rw [←Finset.mul_prod_erase univ (fun j => r j (x j)) (mem_univ i)]
    congr 1
    · simp [r]
    · apply Finset.prod_congr rfl
      intro j hj
      simp [r,(Finset.mem_erase.mp hj).1]
  simp_rw [hterm]
  rw [prodMass_sum]
  rw [←Finset.mul_prod_erase univ (fun j => ∑ a,r j a) (mem_univ i)]
  have hrest : (∏ j∈(univ : Finset I).erase i,∑ a,r j a)=1 := by
    apply Finset.prod_eq_one
    intro j hj
    simp [r,(Finset.mem_erase.mp hj).1,hp1]
  rw [hrest, mul_one]
  simp [r]

/-- Exact nonuniform identity on independent local inputs, where z
are the separate predictive labels and f is the central label.
The only geometrical assumption is that a supported one-block move
within a central fiber cannot change its predictive label. -/
theorem independent_label_identity {Z : I → Type} {Y : Type}
    [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [Fintype Y] [DecidableEq Y]
    (p : (i : I) → X i → ℝ) (hp : ∀ i x,0≤p i x)
    (hp1 : ∀ i,∑ x,p i x=1)
    (z : (i : I) → X i → Z i) (f : Plant Z → Y)
    (hmove : ∀ x x' : Plant X,0<prodMass p x → 0<prodMass p x' →
      f (fun i => z i (x i))=f (fun i => z i (x' i)) →
      (∃ i,∀ j,j≠i → x j=x' j) →
      (fun i => z i (x i))=(fun i => z i (x' i))) :
    conditionalWyner (fun x => f (fun i => z i (x i))) (prodMass p) =
      (∑ i,entropy (sliceMass (z i) (p i))) -
        entropy (sliceMass (fun x => f (fun i => z i (x i))) (prodMass p)) := by
  have h := conditional_common_label (prodMass p)
    (fun x => Finset.prod_nonneg (fun i _ => hp i (x i)))
    (by rw [prodMass_sum]; simp [hp1])
    (fun x i => z i (x i)) f hmove
    (separate_labels_product p hp z)
  change conditionalWyner (fun x => f (fun i => z i (x i))) (prodMass p) = _ at h
  rw [h,separate_label_law,entropy_product]
  · rfl
  · intro i k
    exact slice_nonneg (z i) (p i) (hp i) k
  · intro i
    exact (slice_mass_total (z i) (p i)).trans (hp1 i)

end Product

end Nightfall.GSP.Information
