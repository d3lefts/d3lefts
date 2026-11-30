import Route1FiniteEntropyProjection
import SynthesisWynerEntropy

namespace Nightfall.TC21
open Finset Real
open Nightfall.Route1FiniteEntropyProjection (H entropy_perspective)
set_option maxHeartbeats 20000000
noncomputable section

/-- Entropy of an arbitrary subprobability vector on a bounded finite set.
The empty and zero-mass cases are included. -/
theorem submass_entropy {X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset X) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (N : ℝ) (hN : 1 ≤ N) (hc : (S.card : ℝ) ≤ N) :
    (∑ x ∈ S, negMulLog (p x)) ≤
      negMulLog (∑ x ∈ S, p x) + (∑ x ∈ S, p x)*Real.log N := by
  classical
  by_cases hS : S.Nonempty
  · let M : ℝ := S.card
    let a : ℝ := ∑ x ∈ S, p x
    have hM : 0 < M := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
    have ha : 0 ≤ a := Finset.sum_nonneg (fun x _ => hp x)
    have hw : (∑ _x ∈ S, (1:ℝ)/M) = 1 := by
      rw [Finset.sum_const,nsmul_eq_mul]
      change M*(1/M) = 1
      field_simp
    have hj := Real.concaveOn_negMulLog.le_map_sum (t := S)
      (w := fun _ => 1/M) (p := p) (fun _ _ => by positivity) hw
      (fun x _ => hp x)
    simp only [smul_eq_mul,← Finset.mul_sum] at hj
    change (1/M)*(∑ x ∈ S, negMulLog (p x)) ≤
      negMulLog ((1/M)*a) at hj
    have hs := mul_le_mul_of_nonneg_left hj hM.le
    have hleft : M*((1/M)*(∑ x ∈ S,negMulLog (p x))) =
        ∑ x ∈ S, negMulLog (p x) := by field_simp
    have hright : M*negMulLog ((1/M)*a) = negMulLog a+a*Real.log M := by
      rw [Real.negMulLog_mul]
      have hlog : negMulLog (1/M) = Real.log M/M := by
        unfold negMulLog
        rw [one_div,Real.log_inv]
        ring
      rw [hlog]
      field_simp <;> ring
    rw [hleft,hright] at hs
    exact hs.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (Real.log_le_log hM hc) ha) _)
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [he,Real.negMulLog_zero]

/-- List version of Fano's entropy estimate, with a real list-size bound.
Only support on C, normalization and the explicit list-cardinality bound
are used. -/
theorem list_entropy {X : Type*} [Fintype X] [DecidableEq X]
    (C S : Finset X) (hSC : S ⊆ C) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x,p x = 1)
    (hsupp : ∀ x ∉ C,p x = 0) (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hM : 1 ≤ (C.card:ℝ)) (hcard : (S.card:ℝ) ≤ Λ) :
    H p ≤ Real.log 2+(∑ x ∈ S,p x)*Real.log Λ+
      (1-∑ x ∈ S,p x)*Real.log (C.card:ℝ) := by
  classical
  let a : ℝ := ∑ x ∈ S,p x
  let b : ℝ := ∑ x ∈ C \ S,p x
  have ha : 0 ≤ a := Finset.sum_nonneg fun x _ => hp x
  have hb : 0 ≤ b := Finset.sum_nonneg fun x _ => hp x
  have hC : ∑ x ∈ C,p x = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ C) (fun x _ hx => hsupp x hx)]
    exact hp1
  have hab : a+b=1 := by
    have h := Finset.sum_sdiff (f := p) hSC
    change b+a = ∑ x ∈ C,p x at h
    linarith
  have hpart : H p = (∑ x ∈ S,negMulLog (p x))+
      ∑ x ∈ C \ S,negMulLog (p x) := by
    unfold H
    rw [← Finset.sum_subset (Finset.subset_univ C)
      (fun x _ hx => by simp [hsupp x hx])]
    rw [add_comm,Finset.sum_sdiff hSC]
  have h1 := submass_entropy S p hp Λ hΛ hcard
  have h2 := submass_entropy (C \ S) p hp (C.card:ℝ) hM
    (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : C \ S ⊆ C))
  have hbin := submass_entropy (univ : Finset Bool)
    (fun z => if z then a else b) (by intro z; cases z <;> simp [ha,hb])
    2 (by norm_num) (by simp)
  simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true,
    Bool.true_eq, add_comm b a] at hbin
  rw [hab] at hbin
  simp only [Real.negMulLog_one,one_mul,zero_add] at hbin
  change (∑ x ∈ S,negMulLog (p x)) ≤ negMulLog a+a*Real.log Λ at h1
  change (∑ x ∈ C \ S,negMulLog (p x)) ≤ negMulLog b+b*Real.log (C.card:ℝ) at h2
  rw [hpart]
  have he : 1-a=b := by linarith
  change _ ≤ Real.log 2+a*Real.log Λ+(1-a)*Real.log (C.card:ℝ)
  rw [he]
  linarith

/-- Entropy chain rule for an arbitrary finite stochastic kernel. -/
theorem kernel_entropy {Z X : Type*} [Fintype Z] [Fintype X]
    (p : Z → ℝ) (k : Z → X → ℝ) (hk : ∀ z, ∑ x,k z x = 1) :
    (∑ z,∑ x,negMulLog (p z*k z x)) =
      H p + ∑ z,p z*H (k z) := by
  unfold H
  simp only [Real.negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,hk,one_mul]

section Channel
variable {Z X W : Type*} [Fintype Z] [Fintype X] [Fintype W] [Nonempty Z]

/-- Finite-channel data processing, proved by conditional entropy concavity.
No information monotonicity is postulated. The Markov chain is the actual
mixture component -> Z -> X with fixed channel k. -/
theorem channel_information_le (w : W → ℝ) (p : W → Z → ℝ) (k : Z → X → ℝ)
    (hw : ∀ j,0 ≤ w j) (hp : ∀ j z,0 ≤ p j z)
    (hk : ∀ z x,0 ≤ k z x) (hk1 : ∀ z,∑ x,k z x=1) :
    H (fun x => ∑ j,w j*(∑ z,p j z*k z x)) -
      ∑ j,w j*H (fun x => ∑ z,p j z*k z x) ≤
      H (fun z => ∑ j,w j*p j z)-∑ j,w j*H (p j) := by
  classical
  let v : W → X → ℝ := fun j x => ∑ z,p j z*k z x
  let m : Z → ℝ := fun z => ∑ j,w j*p j z
  let q : W → X → Z → ℝ := fun j x z =>
    if v j x = 0 then 1/(Fintype.card Z:ℝ) else p j z*k z x/v j x
  have hv : ∀ j x,0 ≤ v j x := fun j x =>
    Finset.sum_nonneg fun z _ => mul_nonneg (hp j z) (hk z x)
  have hq : ∀ j x z,0 ≤ q j x z := by
    intro j x z
    unfold q
    split_ifs
    · positivity
    · exact div_nonneg (mul_nonneg (hp j z) (hk z x)) (hv j x)
  have hN : (Fintype.card Z:ℝ) ≠ 0 := by positivity
  have hq1 : ∀ j x,∑ z,q j x z = 1 := by
    intro j x
    by_cases h : v j x = 0
    · simp [q,h,hN]
    · simp only [q,if_neg h,← Finset.sum_div]
      change v j x/v j x = 1
      exact div_self h
  have hfactor : ∀ j x z,v j x*q j x z=p j z*k z x := by
    intro j x z
    by_cases h : v j x=0
    · have hle : p j z*k z x ≤ v j x :=
        Finset.single_le_sum (fun y _ => mul_nonneg (hp j y) (hk y x)) (Finset.mem_univ z)
      have hz : p j z*k z x=0 := by
        linarith [mul_nonneg (hp j z) (hk z x)]
      simp [h,hz]
    · simp only [q,if_neg h]
      field_simp
  have hconc (x : X) :=
    entropy_perspective (fun j => w j*v j x) (fun j => q j x)
      (fun j => mul_nonneg (hw j) (hv j x)) (fun j => hq j x)
      (fun j => hq1 j x)
  have hsum := Finset.sum_le_sum (s := (univ : Finset X)) (fun x _ => hconc x)
  simp only [Finset.sum_add_distrib] at hsum
  have hR : (∑ x, H (fun z => ∑ j,w j*v j x*q j x z)) =
      H m + ∑ z,m z*H (k z) := by
    unfold H
    have he (x : X) (z : Z) :
        (∑ j,w j*v j x*q j x z)=m z*k z x := by
      unfold m
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc,hfactor]
      ring
    simp_rw [he]
    rw [Finset.sum_comm]
    exact kernel_entropy m k hk1
  have hcomponent (j : W) :
      H (v j) + ∑ x,v j x*H (q j x) =
        H (p j) + ∑ z,p j z*H (k z) := by
    rw [← kernel_entropy (v j) (q j) (hq1 j)]
    simp_rw [hfactor]
    rw [Finset.sum_comm]
    exact kernel_entropy (p j) k hk1
  have hsecond :
      (∑ x,∑ j,w j*v j x*H (q j x)) =
        ∑ j,w j*(∑ x,v j x*H (q j x)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hcomp :
      (∑ j,w j*H (v j)) + ∑ j,w j*(∑ x,v j x*H (q j x)) =
        (∑ j,w j*H (p j)) + ∑ j,w j*(∑ z,p j z*H (k z)) := by
    simp only [← Finset.sum_add_distrib,← mul_add,hcomponent]
  have hlin :
      (∑ z,m z*H (k z)) = ∑ j,w j*(∑ z,p j z*H (k z)) := by
    unfold m
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [hsecond,hR,hlin] at hsum
  change H (fun x => ∑ j,w j*v j x)-∑ j,w j*H (v j) ≤
    H m-∑ j,w j*H (p j)
  change H (fun x => ∑ j,w j*v j x)+
    (∑ j,w j*(∑ x,v j x*H (q j x))) ≤
      H m+∑ j,w j*(∑ z,p j z*H (k z)) at hsum
  linarith

end Channel
end
end Nightfall.TC21
#print axioms Nightfall.TC21.list_entropy
#print axioms Nightfall.TC21.channel_information_le
