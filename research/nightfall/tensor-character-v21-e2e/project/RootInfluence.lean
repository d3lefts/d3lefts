import RootAvg
import BaseModels
import AaronsonAmbainis.Row.Sensitivity
import AaronsonAmbainis.Row.Markov
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace Nightfall.TensorCharacterV21
open Finset
open AaronsonAmbainis
set_option maxHeartbeats 20000000

private theorem av_add {X : Type*} [Fintype X] (f g : X → ℝ) :
    avg (fun x => f x+g x) = avg f+avg g := by
  simp [avg,Finset.sum_add_distrib,add_div]
private theorem av_scale {X : Type*} [Fintype X] (a : ℝ) (f : X → ℝ) :
    avg (fun x => a*f x) = a*avg f := by
  simp [avg,← Finset.mul_sum,mul_div_assoc]
private theorem av_const {X : Type*} [Fintype X] [Nonempty X] (a : ℝ) :
    avg (fun _ : X => a) = a := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [avg,hn,nsmul_eq_mul,mul_comm]
private theorem av_nonneg {X : Type*} [Fintype X] (f : X → ℝ) (h : ∀ x, 0 ≤ f x) :
    0 ≤ avg f := by
  unfold avg
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)
private theorem av_mono {X : Type*} [Fintype X] (f g : X → ℝ) (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)
private theorem av_sum {X J : Type*} [Fintype X] [Fintype J] (f : J → X → ℝ) :
    avg (fun x => ∑ j,f j x) = ∑ j,avg (f j) := by
  unfold avg
  rw [Finset.sum_comm,Finset.sum_div]

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def subpoly (U : Finset I) (c : Finset I → ℝ) (x : I → Bool) : ℝ :=
  ∑ S ∈ U.powerset,c S * chi S x

private theorem subpoly_insert (i : I) (U : Finset I) (hi : i ∉ U)
    (c : Finset I → ℝ) (x : I → Bool) :
    subpoly (insert i U) c x =
      subpoly U c x + (if x i then -1 else 1) * subpoly U (fun S => c (insert i S)) x := by
  unfold subpoly
  rw [Finset.sum_powerset_insert hi,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  have hn : i ∉ S := fun h => hi ((Finset.mem_powerset.mp hS) h)
  unfold chi
  rw [Finset.prod_insert hn]
  ring

private def flipBit (i : I) (x : I → Bool) : I → Bool :=
  fun j => if j = i then !x j else x j
private theorem flipBit_twice (i : I) (x : I → Bool) : flipBit i (flipBit i x) = x := by
  funext j
  by_cases h : j=i <;> simp [flipBit,h]
private theorem av_flip (i : I) (f : (I → Bool) → ℝ) :
    avg (fun x => f (flipBit i x)) = avg f := by
  unfold avg
  congr 1
  exact Equiv.sum_comp (Function.Involutive.toPerm (flipBit i) (flipBit_twice i)) f
private theorem subpoly_flip (i : I) (U : Finset I) (hi : i ∉ U)
    (c : Finset I → ℝ) (x : I → Bool) :
    subpoly U c (flipBit i x) = subpoly U c x := by
  unfold subpoly
  apply Finset.sum_congr rfl
  intro S hS
  congr 1
  unfold chi
  apply Finset.prod_congr rfl
  intro j hj
  have hne : j ≠ i := fun he => hi ((Finset.mem_powerset.mp hS) (he ▸ hj))
  simp [flipBit,hne]

private theorem split_moments (i : I) (U : Finset I) (hi : i ∉ U)
    (c : Finset I → ℝ) :
    let f := subpoly U c
    let g := subpoly U (fun S => c (insert i S))
    avg (fun x => (subpoly (insert i U) c x)^2) =
      avg (fun x => (f x)^2) + avg (fun x => (g x)^2) ∧
    avg (fun x => (subpoly (insert i U) c x)^4) =
      avg (fun x => (f x)^4) + 6*avg (fun x => (f x)^2*(g x)^2) +
      avg (fun x => (g x)^4) := by
  dsimp only
  let f := subpoly U c
  let g := subpoly U (fun S => c (insert i S))
  let F := subpoly (insert i U) c
  have h (x : I → Bool) : F x = f x + (if x i then -1 else 1)*g x :=
    subpoly_insert i U hi c x
  have hf (x : I → Bool) : f (flipBit i x) = f x := subpoly_flip i U hi c x
  have hg (x : I → Bool) : g (flipBit i x) = g x :=
    subpoly_flip i U hi _ x
  have h2 (x : I → Bool) :
      (F x)^2 + (F (flipBit i x))^2 = 2*((f x)^2+(g x)^2) := by
    rw [h x,h (flipBit i x),hf,hg]
    cases hb : x i <;> simp [flipBit,hb] <;> ring
  have h4 (x : I → Bool) :
      (F x)^4 + (F (flipBit i x))^4 =
        2*((f x)^4 + 6*((f x)^2*(g x)^2)+(g x)^4) := by
    rw [h x,h (flipBit i x),hf,hg]
    cases hb : x i <;> simp [flipBit,hb] <;> ring
  have e2 := congrArg avg (funext h2)
  have e4 := congrArg avg (funext h4)
  simp only [av_add,av_scale] at e2 e4
  rw [show (avg fun x => (F (flipBit i x))^2) = avg (fun x => (F x)^2) from av_flip i (fun x => (F x)^2)] at e2
  rw [show (avg fun x => (F (flipBit i x))^4) = avg (fun x => (F x)^4) from av_flip i (fun x => (F x)^4)] at e4
  change (avg fun x => (F x)^2) = (avg fun x => (f x)^2) + (avg fun x => (g x)^2) ∧
    (avg fun x => (F x)^4) = (avg fun x => (f x)^4) + 6*(avg fun x => (f x)^2*(g x)^2) + (avg fun x => (g x)^4)
  exact ⟨by linarith only [e2],by linarith only [e4]⟩

theorem subpoly_parseval (U : Finset I) (c : Finset I → ℝ) :
    avg (fun x => (subpoly U c x)^2) = ∑ S ∈ U.powerset,(c S)^2 := by
  induction U using Finset.induction_on generalizing c with
  | empty => simp [subpoly,chi,av_const]
  | @insert i U hi ih =>
    rw [(split_moments i U hi c).1,ih c,ih (fun S => c (insert i S)),
      Finset.sum_powerset_insert hi]

theorem degree_fourth_moment (U : Finset I) (c : Finset I → ℝ) (r : ℕ)
    (hd : ∀ S ⊆ U, r < S.card → c S = 0) :
    avg (fun x => (subpoly U c x)^4) ≤
      (9:ℝ)^r * (avg (fun x => (subpoly U c x)^2))^2 := by
  induction U using Finset.induction_on generalizing c r with
  | empty =>
    simp only [subpoly,Finset.powerset_empty,Finset.sum_singleton,chi,Finset.prod_empty,mul_one,av_const]
    have h : 1 ≤ (9:ℝ)^r := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ((c ∅)^2))]
  | @insert i U hi ih =>
    let f := subpoly U c
    let g := subpoly U (fun S => c (insert i S))
    let a := avg (fun x => (f x)^2)
    let b := avg (fun x => (g x)^2)
    have hf : ∀ S ⊆ U,r<S.card → c S=0 :=
      fun S hs h => hd S (hs.trans (Finset.subset_insert i U)) h
    have ha : 0 ≤ a := av_nonneg _ (fun _ => sq_nonneg _)
    have hb : 0 ≤ b := av_nonneg _ (fun _ => sq_nonneg _)
    have hf4 := ih c r hf
    have hsplit := split_moments i U hi c
    rw [hsplit.1,hsplit.2]
    cases r with
    | zero =>
      have hg0 (x : I → Bool) : g x = 0 := by
        unfold g subpoly
        apply Finset.sum_eq_zero
        intro S hS
        have hsub : insert i S ⊆ insert i U :=
          Finset.insert_subset_insert _ (Finset.mem_powerset.mp hS)
        change c (insert i S) * chi S x = 0
        rw [hd _ hsub (Finset.card_pos.mpr ⟨i,Finset.mem_insert_self _ _⟩),zero_mul]
      change avg (fun x => (f x)^4) + 6*avg (fun x => (f x)^2*(g x)^2) +
        avg (fun x => (g x)^4) ≤ (9:ℝ)^0*(a+b)^2
      have hh : b = 0 := by simp [b,hg0,av_const]
      simpa [hh,hg0,av_const,a,f] using hf4
    | succ r =>
      have hg : ∀ S ⊆ U,r<S.card → c (insert i S)=0 := by
        intro S hs h
        apply hd _ (Finset.insert_subset_insert _ hs)
        rw [Finset.card_insert_of_notMem (fun h' => hi (hs h'))]
        omega
      have hg4 := ih (fun S => c (insert i S)) r hg
      let A := avg (fun x => (f x)^4)
      let B := avg (fun x => (g x)^4)
      let C := avg (fun x => (f x)^2*(g x)^2)
      have hA : A ≤ (9:ℝ)^(r+1)*a^2 := hf4
      have hB : B ≤ (9:ℝ)^r*b^2 := hg4
      have hA0 : 0 ≤ A := av_nonneg _ (fun _ => by positivity)
      have hB0 : 0 ≤ B := av_nonneg _ (fun _ => by positivity)
      have hC0 : 0 ≤ C := av_nonneg _ (fun _ => by positivity)
      have hCS : C^2 ≤ A*B := by
        have h := avg_cauchy (fun x => (f x)^2) (fun x => (g x)^2)
        simpa only [← pow_mul,show 2*2=4 by decide] using h
      have hcross : C ≤ 3*(9:ℝ)^r*a*b := by
        have hprod := mul_le_mul hA hB hB0 (by positivity)
        have hs : C^2 ≤ (3*(9:ℝ)^r*a*b)^2 := by
          calc
            _ ≤ A*B := hCS
            _ ≤ _ := hprod.trans_eq (by rw [pow_succ]; ring)
        by_contra! hgt
        have hh : 0 < C + 3*(9:ℝ)^r*a*b := by
          have h0 : 0 ≤ 3*(9:ℝ)^r*a*b := by positivity
          linarith
        nlinarith [mul_pos (sub_pos.mpr hgt) hh]
      change A+6*C+B ≤ (9:ℝ)^(r+1)*(a+b)^2
      rw [pow_succ] at hA ⊢
      nlinarith only [hA,hB,hcross,mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 9) r) (sq_nonneg b)]

theorem subpoly_l2_l1 (U : Finset I) (c : Finset I → ℝ) (r : ℕ)
    (hd : ∀ S ⊆ U,r<S.card → c S=0) :
    Real.sqrt (∑ S ∈ U.powerset,(c S)^2) ≤
      (3:ℝ)^r * avg (fun x => |subpoly U c x|) := by
  let a := avg (fun x => (subpoly U c x)^2)
  let b := avg (fun x => |subpoly U c x|)
  have ha : 0 ≤ a := av_nonneg _ (fun _ => sq_nonneg _)
  have hb : 0 ≤ b := av_nonneg _ (fun _ => abs_nonneg _)
  have hf := degree_fourth_moment U c r hd
  have hi := avg_moment_interpolation (subpoly U c)
  have h : a^3 ≤ b^2*((9:ℝ)^r*a^2) :=
    hi.trans (mul_le_mul_of_nonneg_left hf (sq_nonneg b))
  rw [← subpoly_parseval]
  change Real.sqrt a ≤ (3:ℝ)^r*b
  by_cases hz : a=0
  · simp [hz]; positivity
  have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
  have h' : a ≤ (9:ℝ)^r*b^2 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
    nlinarith only [h]
  have he : ((3:ℝ)^r*b)^2 = (9:ℝ)^r*b^2 := by
    rw [mul_pow,← pow_mul, Nat.mul_comm r 2, pow_mul]
    norm_num
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity,by rw [he]; exact h'⟩

-- Full Walsh coefficient influence, without restrictions on the alphabet size.
noncomputable def walshRoot {I : Type*} [Fintype I] [DecidableEq I]
    (c : Finset I → ℝ) (i : I) : ℝ :=
  Real.sqrt (∑ S : Finset I with i ∈ S,(c S)^2)

private theorem root_derivative_bound (c : Finset I → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hc : ∀ S,d<S.card → c S=0) (i : I) :
    walshRoot c i ≤ (3:ℝ)^(d-1) *
      avg (fun x => |(subpoly univ c x - subpoly univ c (flipBit i x))/2|) := by
  classical
  let U : Finset I := univ.erase i
  have hi : i ∉ U := by simp [U]
  have hU : insert i U = univ := by simp [U]
  let g := subpoly U (fun S => c (insert i S))
  have hg (x : I → Bool) : |(subpoly univ c x-subpoly univ c (flipBit i x))/2| = |g x| := by
    rw [← hU,subpoly_insert i U hi c x,subpoly_insert i U hi c (flipBit i x),
      subpoly_flip i U hi c x,subpoly_flip i U hi _ x]
    change |(subpoly U c x + (if x i then -1 else 1)*g x -
      (subpoly U c x + (if flipBit i x i then -1 else 1)*g x))/2| = |g x|
    have hflip : flipBit i x i = !x i := by simp [flipBit]
    rw [hflip]
    rcases Bool.eq_false_or_eq_true (x i) with h | h <;> rw [h]
    · rw [show (!true) = false from rfl, if_pos rfl, if_neg (by decide : ¬ (false = true))]
      rw [show (subpoly U c x + -1*g x - (subpoly U c x + 1*g x))/2 = -g x by ring, abs_neg]
    · rw [show (!false) = true from rfl, if_pos rfl, if_neg (by decide : ¬ (false = true))]
      rw [show (subpoly U c x + 1*g x - (subpoly U c x + -1*g x))/2 = g x by ring]
  have hsum : (∑ S : Finset I with i ∈ S,(c S)^2) =
      ∑ S ∈ U.powerset,(c (insert i S))^2 := by
    rw [Finset.sum_filter,← Finset.powerset_univ,← hU,Finset.sum_powerset_insert hi]
    have hz : (∑ S ∈ U.powerset, if i ∈ S then (c S)^2 else 0)=0 := by
      apply Finset.sum_eq_zero
      intro S hS
      simp [show i ∉ S from fun h => hi ((Finset.mem_powerset.mp hS) h)]
    rw [hz,zero_add]
    simp
  unfold walshRoot
  rw [hsum]
  simp_rw [hg]
  apply subpoly_l2_l1 U (fun S => c (insert i S)) (d-1)
  intro S hs h
  apply hc
  rw [Finset.card_insert_of_notMem (fun h' => hi (hs h'))]
  omega

-- The pointwise L1 bound follows from the already-certified Markov/sensitivity
-- theorem after translating the cube origin to x and normalizing by M.
private theorem pointwise_derivative_sum (c : Finset I → ℝ) (d : ℕ) (M : ℝ)
    (hM : 0 < M) (hc : ∀ S,d<S.card → c S=0)
    (hbound : ∀ x, |subpoly univ c x| ≤ M) (x : I → Bool) :
    (∑ i,|(subpoly univ c x-subpoly univ c (flipBit i x))/2|) ≤ 2*(d:ℝ)^2*M := by
  classical
  let shift (y : I → Bool) : I → Bool := fun j => if y j then !x j else x j
  let F (y : I → Bool) := subpoly univ c (shift y)/M
  have hF : ∀ y, |F y| ≤ 1 := by
    intro y
    unfold F
    rw [abs_div,abs_of_pos hM]
    exact (div_le_one hM).2 (hbound _)
  have hdeg : HasDegreeLE F d := by
    refine ⟨fun S => c S*chi S x/M,fun S h => by simp [hc S h],?_⟩
    intro y
    unfold F subpoly
    rw [Finset.powerset_univ,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S _
    have he : chi S (shift y) = chi S x*chi S y := by
      unfold chi
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      cases hx : x j <;> cases hy : y j <;> norm_num [shift,hx,hy]
    rw [he]
    ring
  have h := AaronsonAmbainis.Row.sum_abs_sub_unit_le AaronsonAmbainis.markovEndpoint F d hF hdeg
  have hzero : shift (AaronsonAmbainis.Row.zero I) = x := by
    funext j
    simp [shift,AaronsonAmbainis.Row.zero]
  have hunit (i : I) : shift (AaronsonAmbainis.Row.unit i) = flipBit i x := by
    funext j
    by_cases he : j=i <;> simp [shift,AaronsonAmbainis.Row.unit,flipBit,he]
  have he (i : I) :
      |F (AaronsonAmbainis.Row.zero I)-F (AaronsonAmbainis.Row.unit i)| =
        (2/M)*|(subpoly univ c x-subpoly univ c (flipBit i x))/2| := by
    unfold F
    rw [hzero,hunit,← sub_div,abs_div,abs_of_pos hM,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    ring
  simp_rw [he,← Finset.mul_sum] at h
  have hh := mul_le_mul_of_nonneg_right h hM.le
  have hn : M ≠ 0 := ne_of_gt hM
  rw [show (2/M)* (∑ i,|(subpoly univ c x-subpoly univ c (flipBit i x))/2|) * M =
      2*(∑ i,|(subpoly univ c x-subpoly univ c (flipBit i x))/2|) by field_simp [hn]] at hh
  linarith

theorem root_influence_sum (c : Finset I → ℝ) (d : ℕ) (M : ℝ)
    (hd : 1 ≤ d) (hM : 0 < M) (hc : ∀ S,d<S.card → c S=0)
    (hbound : ∀ x, |subpoly univ c x| ≤ M) :
    (∑ i,walshRoot c i) ≤ 2*(d:ℝ)^2*(3:ℝ)^(d-1)*M := by
  calc
    _ ≤ ∑ i, (3:ℝ)^(d-1)*avg
        (fun x => |(subpoly univ c x-subpoly univ c (flipBit i x))/2|) :=
      Finset.sum_le_sum (fun i _ => root_derivative_bound c d hd hc i)
    _ = (3:ℝ)^(d-1)*avg
        (fun x => ∑ i, |(subpoly univ c x-subpoly univ c (flipBit i x))/2|) := by
      rw [← Finset.mul_sum,av_sum]
    _ ≤ (3:ℝ)^(d-1)*(2*(d:ℝ)^2*M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← av_const (X := I → Bool) (2*(d:ℝ)^2*M)]
      exact av_mono _ _ (pointwise_derivative_sum c d M hM hc hbound)
    _ = _ := by ring

end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.subpoly_parseval
#print axioms Nightfall.TensorCharacterV21.degree_fourth_moment
#print axioms Nightfall.TensorCharacterV21.subpoly_l2_l1
#print axioms Nightfall.TensorCharacterV21.root_influence_sum
