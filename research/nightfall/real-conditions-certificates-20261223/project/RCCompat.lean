import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! One Mathlib lemma used by the copied package that the repository's pinned Mathlib lacks. -/

namespace MvPolynomial

theorem IsHomogeneous.eval_smul {R σ : Type*} [CommSemiring R] {F : MvPolynomial σ R} {n : ℕ}
    (hF : F.IsHomogeneous n) (t : R) (a : σ → R) :
    eval (t • a) F = t ^ n * eval a F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = n := by
    have h := hF (mem_support_iff.mp hd)
    have h' : d.degree = n := by
      rw [← h, Finsupp.degree_eq_weight_one]
      rfl
    rwa [Finsupp.degree_apply] at h'
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

end MvPolynomial
