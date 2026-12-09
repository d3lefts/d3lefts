import GESlowLeakLagrangeDifferenceBound

namespace Nightfall.GEv6.InjectionLaw
open Finset Polynomial
noncomputable section
variable {T : Type} [DecidableEq T]

private theorem abs_prod_real (s : Finset T) (f : T → ℝ) :
    |∏ j ∈ s, f j| = ∏ j ∈ s, |f j| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi,prod_insert hi,abs_mul,ih]

/-- The zero-node factor contributes x/node i, while all other factors
are bounded by their positive-node coefficient at zero. -/
theorem lagrange_zero_node_product_bound (s : Finset T) (v : T → ℝ)
    (z i : T) (hz : z ∈ s) (hiz : i ≠ z) (hvz : v z = 0)
    (hvi : 0 < v i) (x : ℝ) (hx : 0 ≤ x)
    (hsmall : ∀ j ∈ (s.erase i).erase z, x ≤ v j)
    (hprod : (∏ j ∈ (s.erase i).erase z, v j/|v i - v j|) ≤ 2) :
    |(Lagrange.basis s v i).eval x| ≤ 2*x/v i := by
  have hem : z ∈ s.erase i := mem_erase.mpr ⟨hiz.symm,hz⟩
  simp only [Lagrange.basis,Polynomial.eval_prod,Lagrange.basisDivisor,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X]
  rw [abs_prod_real, ← mul_prod_erase _ _ hem]
  have hz0 : |(v i-v z)⁻¹*(x-v z)| = x/v i := by
    rw [hvz,sub_zero,sub_zero,abs_mul,abs_inv,abs_of_pos hvi,abs_of_nonneg hx,div_eq_mul_inv]
    ring
  rw [hz0]
  have hr :
      (∏ j ∈ (s.erase i).erase z, |(v i-v j)⁻¹*(x-v j)|) ≤
        ∏ j ∈ (s.erase i).erase z, v j/|v i - v j| := by
    apply Finset.prod_le_prod₀
    · intro j hj
      exact abs_nonneg _
    · intro j hj
      have h := hsmall j hj
      rw [abs_mul,abs_inv,abs_of_nonpos (sub_nonpos.mpr h),div_eq_mul_inv,mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (abs_nonneg _))
  calc
    _ ≤ (x/v i)*2 := mul_le_mul_of_nonneg_left (hr.trans hprod) (div_nonneg hx hvi.le)
    _ = _ := by ring

end
end Nightfall.GEv6.InjectionLaw
