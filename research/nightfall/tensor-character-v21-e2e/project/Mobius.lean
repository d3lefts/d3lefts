import Wave2Models

namespace Nightfall.TensorCharacterV12.Wave2
open Finset
set_option maxHeartbeats 5000000
theorem sum_powerset_insert_eq {I : Type*} [DecidableEq I]
    (f : Finset I → ℝ) (S : Finset I) (a : I) (ha : a ∉ S) :
    (∑ T ∈ (insert a S).powerset, f T) =
      (∑ T ∈ S.powerset, f T) + ∑ T ∈ S.powerset, f (insert a T) := by
  classical
  rw [Finset.powerset_insert]
  have hd : Disjoint S.powerset (S.powerset.image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro T hT hI
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hI
    exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self _ _))
  rw [Finset.sum_union hd]
  congr 1
  apply Finset.sum_image
  intro U hU V hV he
  have hu : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
  have hv : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
  ext x
  by_cases hx : x = a
  · subst x
    simp [hu, hv]
  · have h := congrArg (fun T : Finset I => x ∈ T) he
    simpa [Finset.mem_insert, hx] using h

theorem mobius_insert {I : Type*} [DecidableEq I]
    (f : Finset I → ℝ) (S : Finset I) (a : I) (ha : a ∉ S) :
    mobius f (insert a S) =
      mobius (fun T => f (insert a T)) S - mobius f S := by
  classical
  unfold mobius
  rw [sum_powerset_insert_eq _ S a ha]
  have hA : (∑ T ∈ S.powerset, (-1 : ℝ)^((insert a S).card-T.card)*f T) =
      -(∑ T ∈ S.powerset, (-1 : ℝ)^(S.card-T.card)*f T) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    have ht : T.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
    rw [Finset.card_insert_of_notMem ha]
    have he : S.card+1-T.card = S.card-T.card+1 := by omega
    rw [he, pow_succ]
    ring
  have hB : (∑ T ∈ S.powerset, (-1 : ℝ)^((insert a S).card-(insert a T).card)*f (insert a T)) =
      ∑ T ∈ S.powerset, (-1 : ℝ)^(S.card-T.card)*f (insert a T) := by
    apply Finset.sum_congr rfl
    intro T hT
    have ht : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem ht]
    have he : S.card+1-(T.card+1) = S.card-T.card := by omega
    rw [he]
  rw [hA,hB]
  ring

theorem mobius_reconstruct {I : Type*} [DecidableEq I]
    (f : Finset I → ℝ) (S : Finset I) :
    (∑ T ∈ S.powerset, mobius f T) = f S := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp [mobius]
  | @insert a S ha ih =>
    rw [sum_powerset_insert_eq _ S a ha]
    have h : (∑ T ∈ S.powerset, mobius f (insert a T)) =
        ∑ T ∈ S.powerset, (mobius (fun U => f (insert a U)) T - mobius f T) := by
      apply Finset.sum_congr rfl
      intro T hT
      exact mobius_insert f T a (fun h => ha (Finset.mem_powerset.mp hT h))
    rw [h, Finset.sum_sub_distrib, ih f, ih (fun U => f (insert a U))]
    ring

end Nightfall.TensorCharacterV12.Wave2
