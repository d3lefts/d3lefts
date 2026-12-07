import GSPArithmeticBudget

namespace Nightfall.GSP.Arithmetic
open scoped BigOperators
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Manuscript
noncomputable section

private def axis {K : Type} [Field K] {n : ℕ} (j : Fin n) : Fin n → K :=
  fun k => if k = j then 1 else 0

private theorem coordinate_sum {K : Type} [Field K] {n : ℕ} (x : Fin n → K) :
    (∑ j, x j • axis j) = x := by
  classical
  funext k
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, axis, mul_ite]

private theorem coord_linear {K : Type} [Field K] {n m : ℕ}
    (L : (Fin n → K) →ₗ[K] (Fin m → K)) (x : Fin n → K) (i : Fin m) :
    L x i = ∑ j, L (axis j) i * x j := by
  classical
  conv_lhs => rw [← coordinate_sum x]
  simp [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The gate-count witness evaluates the actual weak-update matrices from
Corollary 3.6, with the chosen mode and affine offset already known. -/
theorem weak_update_arithmetic {K I A : Type} [Field K] [Fintype K]
    [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    [∀ i, FiniteDimensional K (X i)]
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (off : A → Plant X) (R : (i : I) → WeakLabel C M i →ₗ[K] X i)
    (p : I → ℕ) (Q : (i : I) → WeakLabel C M i ≃ₗ[K] (Fin (p i) → K))
    (a : A) :
    let D := (i : I) × Fin (p i)
    ∃ c : D → Circuit K D,
      (∀ (z : Plant (WeakLabel C M)) (s : D),
        eval (fun j => Q j.1 (z j.1) j.2) (c s) =
          Q s.1 (weakAffine C M off R a z s.1) s.2) ∧
      (∑ s, operationCount (c s)) ≤
        2 * ((∑ i, ∑ j, p i * p j) + ∑ i, p i) := by
  classical
  let D := (i : I) × Fin (p i)
  let L (i j : I) : (Fin (p j) → K) →ₗ[K] (Fin (p i) → K) :=
    (Q i).toLinearMap.comp ((weakEdge C M R a i j).comp (Q j).symm.toLinearMap)
  let B (i : D) : K := Q i.1 (rowEvalMap (localRows C M i.1) (off a i.1)) i.2
  let W (i j : D) : K := L i.1 j.1 (axis j.2) i.2
  obtain ⟨c,he,hcost⟩ := block_affine_bound K I p W B
  refine ⟨c, ?_, hcost⟩
  intro z i
  rw [he, Fintype.sum_sigma]
  change B i + (∑ j : I, ∑ k : Fin (p j),
    L i.1 j (axis k) i.2 * Q j (z j) k) =
    Q i.1 (weakAffine C M off R a z i.1) i.2
  simp_rw [← coord_linear]
  simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  simp [weakAffine, B, map_add, map_sum, Finset.sum_apply, add_comm]

end
end Nightfall.GSP.Arithmetic
