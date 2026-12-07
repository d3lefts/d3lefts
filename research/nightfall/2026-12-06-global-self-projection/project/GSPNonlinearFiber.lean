import GSPArms
import GSPAffineInformation

namespace Nightfall.GSP.NonlinearFiber
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation
open Nightfall.GSP.Relabel Nightfall.GSP.Arms Nightfall.GSP.Fano
noncomputable section

/-- The two noncentral blocks of Proposition 7.3. Bool is the binary
selector; the false/true blocks correspond to a and b respectively. -/
abbrev Blocks (V : Type) : Bool → Type
  | false => V
  | true => Bool

instance {V : Type} [Fintype V] (i : Bool) : Fintype (Blocks V i) := by
  cases i <;> infer_instance
instance {V : Type} [DecidableEq V] (i : Bool) : DecidableEq (Blocks V i) := by
  cases i <;> infer_instance
instance {V : Type} [Nonempty V] (i : Bool) : Nonempty (Blocks V i) := by
  cases i <;> infer_instance

def pair {V : Type} (a : V) (b : Bool) : Plant (Blocks V)
  | false => a
  | true => b

def pairEquiv (V : Type) : (V × Bool) ≃ Plant (Blocks V) where
  toFun x := pair x.1 x.2
  invFun x := (x false,x true)
  left_inv := by intro x; rfl
  right_inv := by intro x; funext i; cases i <;> rfl

variable {V : Type} [Fintype V] [DecidableEq V] [Zero V] [Nontrivial V]

def output (x : Plant (Blocks V)) : V := if x true then x false else 0
def tagLocal : (i : Bool) → Blocks V i → Bool
  | false,a => decide (a≠0)
  | true,b => b

def zeroTag (x : Word) : Bool := !(x false && x true)

def source (V : Type) [Fintype V] : Plant (Blocks V) → ℝ :=
  prodMass (fun i=>uniform (Blocks V i))

def s (V : Type) [Fintype V] : ℝ := (Fintype.card V:ℝ)⁻¹

theorem s_pos : 0<s V := by unfold s; positivity

theorem s_lt_one : s V<1 := by
  unfold s
  have h : (1:ℝ)<Fintype.card V := by exact_mod_cast Fintype.one_lt_card
  exact inv_lt_one_of_one_lt₀ h

theorem source_nonneg (x : Plant (Blocks V)) : 0 ≤ source V x := by
  unfold source prodMass
  exact Finset.prod_nonneg fun i _=>uniform_nonnegative (Blocks V i) (x i)

theorem source_total : ∑ x,source V x=1 := by
  unfold source
  rw [prodMass_sum]
  simp [uniform_total]

theorem source_constant (x : Plant (Blocks V)) : source V x=s V/2 := by
  unfold source prodMass s
  rw [Fintype.prod_bool]
  simp [uniform,div_eq_mul_inv] <;> ring

theorem tag_surjective (i : Bool) : Function.Surjective (tagLocal (V:=V) i) := by
  cases i with
  | false =>
    intro k
    cases k with
    | false => exact ⟨0,by simp [tagLocal]⟩
    | true =>
      obtain ⟨a,ha⟩ := exists_ne (0:V)
      exact ⟨a,by simp [tagLocal,ha]⟩
  | true => exact fun k=>⟨k,rfl⟩

theorem zero_output_tag (x : Plant (Blocks V)) :
    output x=0 ↔ zeroTag (labels tagLocal x)=true := by
  cases h : x true <;> simp [output,zeroTag,labels,tagLocal,h]

theorem local_tag_false_mass :
    sliceMass (tagLocal (V:=V) false) (uniform V) false=s V := by
  unfold sliceMass
  simp [tagLocal,uniform,s]

theorem local_tag_true_mass :
    sliceMass (tagLocal (V:=V) false) (uniform V) true=1-s V := by
  have h := slice_mass_total (tagLocal (V:=V) false) (uniform V)
  rw [Fintype.sum_bool,local_tag_false_mass,uniform_total] at h
  linarith

theorem local_bit_mass (b : Bool) :
    sliceMass (tagLocal (V:=V) true) (uniform Bool) b=1/2 := by
  unfold sliceMass
  cases b <;> simp [tagLocal,uniform]

def tagMass : Word → ℝ := sliceMass (labels (tagLocal (V:=V))) (source V)

theorem tagMass_formula (w : Word) :
    tagMass (V:=V) w=(if w false then 1-s V else s V)/2 := by
  unfold tagMass source labels
  rw [separate_label_law]
  unfold prodMass
  rw [Fintype.prod_bool]
  change sliceMass (tagLocal (V:=V) true) (uniform Bool) (w true) * sliceMass (tagLocal (V:=V) false) (uniform V) (w false) = _
  rw [local_bit_mass]
  cases h : w false
  · rw [local_tag_false_mass (V:=V)]
    norm_num <;> ring
  · rw [local_tag_true_mass (V:=V)]
    norm_num <;> ring

theorem zeroTag_mass :
    sliceMass zeroTag (tagMass (V:=V)) true=(1+s V)/2 := by
  unfold sliceMass
  rw [sum_four]
  simp [tagMass_formula,zeroTag,origin,armA,armB,corner] <;> ring

theorem actual_zero_mass :
    sliceMass output (source V) 0=(1+s V)/2 := by
  have h : sliceMass output (source V) 0=
      sliceMass (zeroTag∘labels tagLocal) (source V) true := by
    unfold sliceMass
    apply Finset.sum_congr rfl
    intro x _
    simp only [Function.comp_apply,zero_output_tag]
  rw [h,←slice_composition]
  exact zeroTag_mass

/-- The three atoms are the actual compressed conditional source,
rather than an independently posited law. -/
theorem compressed_zero_fiber :
    sliceMass (labels (tagLocal (V:=V))) (conditionalMass output (source V) 0)=
      law (s V/(1+s V)) ((1-s V)/(1+s V)) (s V/(1+s V)) := by
  classical
  have hp : conditionalMass output (source V) 0=
      conditionalMass (zeroTag∘labels tagLocal) (source V) true := by
    funext x
    unfold conditionalMass
    have hmass : sliceMass output (source V) 0 = sliceMass (zeroTag∘labels tagLocal) (source V) true := by
      unfold sliceMass
      apply Finset.sum_congr rfl
      intro u _
      simp only [Function.comp_apply,zero_output_tag]
    rw [hmass]
    congr 1
    simp only [Function.comp_apply]
    by_cases hx : output x=0
    · rw [if_pos hx, if_pos ((zero_output_tag x).mp hx)]
    · rw [if_neg hx, if_neg (fun h=>hx ((zero_output_tag x).mpr h))]
  rw [hp,slice_conditional_composition]
  change conditionalMass zeroTag (tagMass (V:=V)) true=_
  funext w
  unfold conditionalMass
  rw [zeroTag_mass,tagMass_formula]
  have hw : w=origin ∨ w=armA ∨ w=armB ∨ w=corner := by
    have h := Finset.mem_univ w
    rw [four_words] at h
    simpa using h
  have hs : 1+s V≠0 := by linarith [s_pos (V:=V)]
  rcases hw with h|h|h|h <;> subst w <;>
    simp [origin,armA,armB,corner,zeroTag,law_origin,law_a,law_b,law_corner] <;>
    field_simp [hs] <;> ring

theorem actual_zero_wyner :
    wyner (conditionalMass output (source V) 0)=
      wyner (law (s V/(1+s V)) ((1-s V)/(1+s V)) (s V/(1+s V))) := by
  classical
  let z := tagLocal (V:=V)
  let p := fun i=>uniform (Blocks V i)
  let R := independentRefinement z tag_surjective p (fun i=>uniform_nonnegative _)
  let q := tagMass (V:=V)
  have hp : source V=lift R q := (independent_reconstruct z tag_surjective p
    (fun i=>uniform_nonnegative _)).symm
  have he : conditionalMass output (source V) 0=
      lift R (conditionalMass zeroTag q true) := by
    funext x
    unfold conditionalMass lift
    rw [actual_zero_mass,show sliceMass zeroTag q true=(1+s V)/2 from zeroTag_mass]
    simp only [zero_output_tag]
    change (if zeroTag (labels z x)=true then source V x else 0)/_ = _
    have hpx := congrFun hp x
    change source V x=q (labels z x)*row R (labels z x) x at hpx
    rw [hpx]
    split_ifs <;> ring
  have hq : ∀ w,0 ≤ q w := slice_nonneg _ _ source_nonneg
  have hmass : sliceMass zeroTag q true≠0 := by
    rw [show sliceMass zeroTag q true=(1+s V)/2 from zeroTag_mass]
    linarith [s_pos (V:=V)]
  rw [he,wyner_lift_eq R _ (conditional_nonneg zeroTag q hq true)
    (conditional_total zeroTag q true hmass)]
  have hc := compressed_zero_fiber (V:=V)
  have hpush : sliceMass (labels z) (conditionalMass output (source V) 0)=
      conditionalMass zeroTag q true := by rw [he,lift_push]
  rw [←hpush,hc]

/-- Actual weighted contribution of the zero-product fiber. -/
theorem actual_weighted_zero_wyner :
    sliceMass output (source V) 0 * wyner (conditionalMass output (source V) 0)=
      binaryEntropy (s V)/2 := by
  rw [actual_zero_mass,actual_zero_wyner]
  exact zero_product_arm_value (s V) s_pos s_lt_one

theorem nonzero_unique (u : V) (hu : u≠0) (x : Plant (Blocks V)) :
    output x=u ↔ x=pair u true := by
  constructor
  · intro h
    have hb : x true=true := by
      cases hbit : x true with
      | false => exfalso; exact hu.symm (by simpa [output,hbit] using h)
      | true => rfl
    have ha : x false=u := by simpa [output,hb] using h
    funext i
    cases i <;> assumption
  · rintro rfl
    rfl

theorem nonzero_fiber_point (u : V) (hu : u≠0) :
    conditionalMass output (source V) u=point (pair u true) := by
  classical
  have hm : sliceMass output (source V) u=s V/2 := by
    unfold sliceMass
    simp_rw [nonzero_unique u hu,source_constant]
    simp
  funext x
  unfold conditionalMass point
  rw [hm]
  simp only [nonzero_unique u hu,source_constant]
  by_cases h : x=pair u true <;> simp [h,(s_pos (V:=V)).ne']

theorem point_wyner_zero (x : Plant (Blocks V)) : wyner (point x)=0 := by
  classical
  have hp : ∀ y,0 ≤ point x y := by intro y; simp [point]; split_ifs <;> norm_num
  have ht : ∑ y,point x y=1 := by simp [point]
  apply le_antisymm
  · simpa [point_entropy] using wyner_le_entropy (point x) hp ht
  · unfold wyner
    apply le_csInf
    · obtain ⟨G,hG⟩ := point_generator (point x) hp ht
      exact ⟨G.cost,G,rfl⟩
    · rintro v ⟨G,rfl⟩
      exact generator_nonnegative _ G

/-- All nonzero fibers are singleton product laws, so the total
conditional Wyner objective is exactly the stated value. -/
theorem nonlinear_pair_wyner_73 :
    conditionalWyner output (source V)=binaryEntropy (s V)/2 := by
  unfold conditionalWyner
  rw [Finset.sum_eq_single (0:V)]
  · exact actual_weighted_zero_wyner
  · intro u _ hu
    rw [nonzero_fiber_point u hu,point_wyner_zero,mul_zero]
  · simp

/-- The zero-product fiber is uniform over its actual m+1 states.
This entropy calculation does not presume the arm law represents
the full microscopic entropy. -/
theorem zero_fiber_entropy :
    entropy (conditionalMass output (source V) 0)=-Real.log (s V/(1+s V)) := by
  classical
  let p := conditionalMass output (source V) 0
  have hm : sliceMass output (source V) 0≠0 := by
    rw [actual_zero_mass]
    linarith [s_pos (V:=V)]
  have htot : ∑ x,p x=1 := conditional_total _ _ _ hm
  have hval : ∀ x,p x=if output x=0 then s V/(1+s V) else 0 := by
    intro x
    unfold p conditionalMass
    rw [actual_zero_mass,source_constant]
    split_ifs
    · have h : 1+s V≠0 := by linarith [s_pos (V:=V)]
      field_simp [h] <;> ring
    · simp
  unfold entropy
  change (∑ x,Real.negMulLog (p x))=_
  have hterm : ∀ x,Real.negMulLog (p x)=p x*(-Real.log (s V/(1+s V))) := by
    intro x
    rw [hval]
    split_ifs <;> simp [Real.negMulLog] <;> ring
  simp_rw [hterm]
  rw [←Finset.sum_mul,htot,one_mul]

theorem nonlinear_pair_conditional_entropy_73 :
    (∑ u,sliceMass output (source V) u *
        entropy (conditionalMass output (source V) u)) =
      Real.log (Fintype.card V)/2 + ((1+s V)/2)*binaryEntropy (s V/(1+s V)) := by
  classical
  rw [Finset.sum_eq_single (0:V)]
  · rw [actual_zero_mass,zero_fiber_entropy]
    have hs : s V≠0 := (s_pos (V:=V)).ne'
    have hp : 1+s V≠0 := by linarith [s_pos (V:=V)]
    have he : 1-s V/(1+s V)=1/(1+s V) := by field_simp [hp] <;> ring
    have hlog : Real.log (Fintype.card V)= -Real.log (s V) := by simp [s,Real.log_inv]
    unfold binaryEntropy Real.negMulLog
    rw [he,Real.log_div hs hp,Real.log_div one_ne_zero hp,Real.log_one,hlog]
    field_simp [hp] <;> ring
  · intro u _ hu
    rw [nonzero_fiber_point u hu,point_entropy,mul_zero]
  · simp

end
end Nightfall.GSP.NonlinearFiber
