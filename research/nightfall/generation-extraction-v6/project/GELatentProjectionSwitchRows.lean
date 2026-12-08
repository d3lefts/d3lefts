import StrongMarkovPathStability

namespace Nightfall.GEv6.LatentProjection
open Finset
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

def retainedRow (q : A → ℝ) (D : Finset A) (a : A) : ℝ :=
  if a ∈ D then q a / (∑ z ∈ D, q z) else 0

/-- Restrict a row to high-probability diagonal states. The original row
dominates (1-η) times the normalized restriction pointwise. -/
theorem retainedRow_law (q : A → ℝ) (D : Finset A) (η : ℝ)
    (hq : ∀ a, 0 ≤ q a) (hη : η < 1)
    (hD : 1-η ≤ ∑ a ∈ D, q a) :
    (∑ a, retainedRow q D a) = 1 ∧
      ∀ a, 0 ≤ retainedRow q D a ∧ (1-η)*retainedRow q D a ≤ q a := by
  classical
  have hs : 0 < ∑ a ∈ D, q a := lt_of_lt_of_le (sub_pos.mpr hη) hD
  refine ⟨?_, ?_⟩
  · simp only [retainedRow]
    have hfilter : (univ : Finset A).filter (fun a => a ∈ D) = D := by
      ext a
      simp
    calc
      (∑ a : A, if a ∈ D then q a / (∑ z ∈ D, q z) else 0) =
          ∑ a ∈ (univ : Finset A).filter (fun a => a ∈ D), q a / (∑ z ∈ D, q z) :=
        (Finset.sum_filter _ _).symm
      _ = 1 := by rw [hfilter, ← Finset.sum_div, div_self (ne_of_gt hs)]
  · intro a
    by_cases ha : a ∈ D
    · rw [retainedRow, if_pos ha]
      refine ⟨div_nonneg (hq a) hs.le, ?_⟩
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hs).mpr ((mul_le_mul_of_nonneg_right hD (hq a)).trans_eq (mul_comm _ _))
    · simp [retainedRow, ha, hq a]

/-- The affine continuation through q is a probability row on [0,1/η].
This applies in particular to a retained diagonal with mass ≥ 1−η. -/
theorem dominatedRow_affine_law (p q : A → ℝ) (η t : ℝ)
    (hη : 0 < η) (ht0 : 0 ≤ t) (ht1 : t ≤ 1/η)
    (hp0 : ∀ a, 0 ≤ p a) (hs : ∀ a, (1-η)*p a ≤ q a)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    (∀ a, 0 ≤ p a + (q a-p a)*t) ∧
      ∑ a, (p a + (q a-p a)*t) = 1 := by
  constructor
  · intro a
    have ht : t*η ≤ 1 := (le_div_iff₀ hη).mp ht1
    calc
      0 ≤ (1-t*η)*p a + t*(q a-(1-η)*p a) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr ht) (hp0 a))
          (mul_nonneg ht0 (sub_nonneg.mpr (hs a)))
      _ = p a + (q a-p a)*t := by ring
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hp, hq]
    ring

end
end Nightfall.GEv6.LatentProjection
