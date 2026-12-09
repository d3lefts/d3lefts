import GESlowLeakObservationCost

namespace Nightfall.GEv6
open Finset Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

/-- Rule R0. One paid original-coordinate read, then a valid proof on
each reached answer. Conditional tolerances average under the true
answer law; zero-probability children can stop immediately. -/
theorem restriction_rule_observation_cost
    (p : (I → A) → ℝ) (hp : ∀ x,0 ≤ p x)
    (d k : ℕ) (i : I) (δ : A → ℝ) (τ : ℝ)
    (hδ : (∑ a,sliceMass (fun x : I → A => x i) p a * δ a) ≤ τ)
    (hchild : ∀ a, 0 < sliceMass (fun x : I → A => x i) p a →
      ObservationCostAt (conditionalMass (fun x : I → A => x i) p a) d (δ a) k) :
    ObservationCostAt p d τ (k+1) := by
  classical
  intro f hf hg
  let obs : I → (I → A) → A := fun i x => x i
  let mass := sliceMass (obs i) p
  have hm (a : A) : 0 ≤ mass a := slice_nonneg (obs i) p hp a
  have hex (a : A) : ∃ r : ReadTree I A, Fits k r ∧
      treeLoss obs f (restrictMass (obs i) p a) r ≤ mass a * δ a := by
    by_cases hpos : 0 < mass a
    · obtain ⟨r,hr,hl⟩ := hchild a hpos f hf hg
      refine ⟨r,hr,?_⟩
      have hscale : treeLoss obs f (restrictMass (obs i) p a) r =
        mass a * treeLoss obs f (conditionalMass (obs i) p a) r := by
        rw [treeLoss_eq_original_mse,treeLoss_eq_original_mse,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        change restrictMass (obs i) p a x * (f x-evalRead obs x r)^2 =
          mass a * (conditionalMass (obs i) p a x*(f x-evalRead obs x r)^2)
        unfold conditionalMass
        change _ = mass a * ((restrictMass (obs i) p a x / mass a) * _)
        field_simp [hpos.ne']
        <;> ring
      rw [hscale]
      exact mul_le_mul_of_nonneg_left hl (hm a)
    · have hz : mass a = 0 := le_antisymm (le_of_not_gt hpos) (hm a)
      have hz' : ∑ x,restrictMass (obs i) p a x = 0 := hz
      have hr0 (x : I → A) : 0 ≤ restrictMass (obs i) p a x := by
        unfold restrictMass
        split <;> simp [hp]
      have he (x : I → A) : restrictMass (obs i) p a x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hr0 x)).mp hz' x (mem_univ x)
      refine ⟨.stop 0,?_ ,?_⟩
      · cases k <;> trivial
      · rw [treeLoss_eq_original_mse]
        simp [he,hz]
  choose r hr hl using hex
  refine ⟨.read i r,?_,?_⟩
  · exact hr
  · exact (Finset.sum_le_sum fun a _ => hl a).trans hδ

end
end Nightfall.GEv6
