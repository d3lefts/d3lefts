import DRS5

/-! # Coherent models on a finite set of cells -/

open scoped Matrix

namespace Nightfall.Monograph

open Nightfall.Realization

section
variable {D : Type} [Fintype D] [DecidableEq D]

/-- The projector on one cell. -/
noncomputable def cellPr (c : D) : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => if i = c then v i else 0
      map_add' := by intro v w; ext i; by_cases h : i = c <;> simp [h]
      map_smul' := by intro a v; ext i; by_cases h : i = c <;> simp [h] }

theorem cellPr_apply (c i : D) (v : EuclideanSpace ℂ D) :
    cellPr c v i = if i = c then v i else 0 := rfl

/-- The elementary resolution into cells. -/
noncomputable def cellRes (D : Type) [Fintype D] [DecidableEq D] :
    Resolution D (EuclideanSpace ℂ D) where
  P := cellPr
  selfAdj c x y := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cellPr_apply, cellPr_apply]
    split_ifs <;> simp
  idem c x := by
    ext i; rw [cellPr_apply, cellPr_apply]; split_ifs <;> rfl
  orth c d h x := by
    ext i; rw [cellPr_apply, cellPr_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    all_goals rfl
  complete x := by
    ext i
    have : (∑ c, cellPr c x) i = ∑ c, cellPr c x i := by simp
    rw [this]; simp only [cellPr_apply]
    rw [Finset.sum_ite_eq]; simp

/-- The operator of a matrix in the cell basis. -/
noncomputable def matOp (H : Matrix D D ℂ) : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => ∑ j, H i j * v j
      map_add' := by intro v w; ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a v; ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }

theorem matOp_apply (H : Matrix D D ℂ) (v : EuclideanSpace ℂ D) (i : D) :
    matOp H v i = ∑ j, H i j * v j := rfl

theorem matOp_herm {H : Matrix D D ℂ} (hH : H.IsHermitian) (x y : EuclideanSpace ℂ D) :
    inner ℂ (matOp H x) y = inner ℂ x (matOp H y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, matOp_apply, map_sum, map_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : (starRingEnd ℂ) (H j i) = H i j := hH.apply i j
  rw [this]; ring

theorem cell_born (ψ : EuclideanSpace ℂ D) (c : D) : bornW (cellRes D) ψ c = ‖ψ c‖ ^ 2 := by
  show (inner ℂ ψ (cellPr c ψ)).re = _
  rw [PiLp.inner_apply, Finset.sum_eq_single c]
  · rw [cellPr_apply, if_pos rfl, inner_self_eq_norm_sq_to_K]
    norm_cast
  · intro i _ hi; rw [cellPr_apply, if_neg hi, inner_zero_right]
  · simp

theorem cell_curr (ħ : ℝ) (H : Matrix D D ℂ) (ψ : EuclideanSpace ℂ D) (c d : D) :
    curr ħ (cellRes D) (matOp H) ψ c d =
      2 / ħ * ((starRingEnd ℂ) (ψ c) * (H c d * ψ d)).im := by
  show 2 / ħ * (inner ℂ ψ (cellPr c (matOp H (cellPr d ψ)))).im = _
  congr 2
  rw [PiLp.inner_apply, Finset.sum_eq_single c]
  · rw [cellPr_apply, if_pos rfl, matOp_apply, Finset.sum_eq_single d]
    · rw [cellPr_apply, if_pos rfl, RCLike.inner_apply]; ring
    · intro j _ hj; rw [cellPr_apply, if_neg hj, mul_zero]
    · simp
  · intro i _ hi; rw [cellPr_apply, if_neg hi, inner_zero_right]
  · simp

end

end Nightfall.Monograph
