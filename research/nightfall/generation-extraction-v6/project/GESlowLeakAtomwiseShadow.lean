import GESlowLeakExactShadowRule

namespace Nightfall.GEv6
open Finset Nightfall.LocalMomentRisk
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nonempty A]

def cylinderMarginal (p : (I → A) → ℝ) (S : Finset I)
    (a : ↥S → A) : ℝ :=
  ∑ x, if (fun i : ↥S => x i) = a then p x else 0

theorem equal_cylinder_marginals_give_local_moments (p q : (I → A) → ℝ) (K : ℕ)
    (h : ∀ (S : Finset I), S.card ≤ K → ∀ a : ↥S → A,
      cylinderMarginal p S a = cylinderMarginal q S a) :
    LocalMomentAgreement p q K := by
  classical
  intro S hS g hg
  let extend : (↥S → A) → I → A := fun a i =>
    if hi : i ∈ S then a ⟨i,hi⟩ else Classical.arbitrary A
  have hcom (x : I → A) : g (extend (fun i : ↥S => x i)) = g x := by
    apply hg
    intro i hi
    simp [extend,hi]
  have hex (p : (I → A) → ℝ) :
      expectation p g = ∑ a : ↥S → A, cylinderMarginal p S a*g (extend a) := by
    unfold expectation cylinderMarginal
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single (fun i : ↥S => x i)]
    · simp [hcom]
    · intro a _ hne
      simp [Ne.symm hne]
    · simp
  rw [hex p,hex q]
  exact Finset.sum_congr rfl fun a _ => by rw [h S hS a]

theorem exact_shadow_from_cylinder_marginals (p q : (I → A) → ℝ) (d n : ℕ) (τ : ℝ)
    (hm : ∀ (S : Finset I), S.card ≤ max (2*d) (d+n) → ∀ a : ↥S → A,
      cylinderMarginal p S a = cylinderMarginal q S a)
    (hq : ObservationCostAt q d τ n) :
    ObservationCostAt p d τ n :=
  exact_shadow_observation_rule p q d n τ
    (equal_cylinder_marginals_give_local_moments p q _ hm) hq

end
end Nightfall.GEv6
