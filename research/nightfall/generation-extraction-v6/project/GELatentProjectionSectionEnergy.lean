import ProductInfluence

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.ProductSpace.Influence Nightfall.ProductSpace.Transfer
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype T]

def sectionAt (f : (I → A) → ℝ) (j : I) (a : A) (x : I → A) : ℝ :=
  f (Function.update x j a)

/-- Conditioning on one read erases that influence and preserves every
other squared resampling influence in expectation. -/
theorem expected_pinfl_section
    (p : I → A → ℝ) (hp1 : ∀ i, ∑ a,p i a=1)
    (f : (I → A) → ℝ) (j k : I) :
    (∑ c,p j c * pinfl p (sectionAt f j c) k) =
      if k=j then 0 else pinfl p f k := by
  classical
  by_cases h : k=j
  · subst k
    have hz (c : A) : pinfl p (sectionAt f j c) j = 0 := by
      unfold pinfl
      simp [sectionAt,Function.update_idem]
    simp [hz]
  · rw [if_neg h]
    let ψ (x : I → A) (b : A) := (f x-f (Function.update x k b))^2/2
    have hcomm (x : I → A) (b c : A) :
        Function.update (Function.update x k b) j c =
        Function.update (Function.update x j c) k b := by
      funext i
      by_cases hj : i=j
      · subst i
        simp [Function.update_of_ne (show j ≠ k from fun hjk => h hjk.symm)]
      · by_cases hk : i=k
        · subst i
          simp [Function.update_of_ne h]
        · simp [Function.update_of_ne hj,Function.update_of_ne hk]
    unfold pinfl
    simp_rw [sectionAt,hcomm]
    simp_rw [Finset.mul_sum]
    calc
      (∑ c,∑ x,∑ b,p j c*(prodMass p x*p k b*ψ (Function.update x j c) b)) =
          ∑ x,∑ c,∑ b,p j c*(prodMass p x*p k b*ψ (Function.update x j c) b) :=
        Finset.sum_comm
      _ = ∑ x,∑ b,∑ c,p j c*(prodMass p x*p k b*ψ (Function.update x j c) b) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x,∑ b,prodMass p x*p k b*(∑ c,p j c*ψ (Function.update x j c) b) := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro b _
        exact Finset.sum_congr rfl fun c _ => by ring
      _ = _ := transport p hp1 j k ψ

/-- Actual finite-component energy drift with unnormalized Bayes weights,
so zero-mass child histories are covered without dividing by their mass. -/
theorem bayes_section_energy_drift
    (P : T → I → A → ℝ) (hP1 : ∀ θ i, ∑ a,P θ i a=1)
    (v : T → ℝ) (f : (I → A) → ℝ) (j : I) :
    (∑ c : A,∑ θ, (v θ*P θ j c)*(∑ k,pinfl (P θ) (sectionAt f j c) k)) =
      (∑ θ,v θ*(∑ k,pinfl (P θ) f k)) -
        ∑ θ,v θ*pinfl (P θ) f j := by
  classical
  have hsingle (θ : T) :
      (∑ c : A, (v θ*P θ j c)*(∑ k,pinfl (P θ) (sectionAt f j c) k)) =
        v θ*(∑ k,pinfl (P θ) f k) - v θ*pinfl (P θ) f j := by
    simp_rw [Finset.mul_sum]
    calc
      (∑ c,∑ k,(v θ*P θ j c)*pinfl (P θ) (sectionAt f j c) k) =
        ∑ k,∑ c,(v θ*P θ j c)*pinfl (P θ) (sectionAt f j c) k := Finset.sum_comm
      _ = ∑ k,v θ*(∑ c,P θ j c * pinfl (P θ) (sectionAt f j c) k) := by
        simp_rw [Finset.mul_sum,mul_assoc]
      _ = _ := by
        simp_rw [expected_pinfl_section (P θ) (hP1 θ)]
        have hsplit : (∑ k : I, v θ*(if k=j then 0 else pinfl (P θ) f k)) =
            ∑ k ∈ (univ : Finset I).erase j, v θ*pinfl (P θ) f k := by
          have he : (univ : Finset I).erase j = univ.filter (fun k => k ≠ j) := by
            ext k
            simp
          rw [he,Finset.sum_filter]
          exact Finset.sum_congr rfl fun k _ => by by_cases h : k=j <;> simp [h]
        rw [hsplit]
        have he := Finset.sum_erase_add (univ : Finset I)
          (fun k => v θ*pinfl (P θ) f k) (Finset.mem_univ j)
        linarith
  rw [Finset.sum_comm]
  simp_rw [hsingle,Finset.sum_sub_distrib]

end
end Nightfall.GEv6.LatentProjection
