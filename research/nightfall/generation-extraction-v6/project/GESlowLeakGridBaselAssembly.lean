import GESlowLeakGridLagrangeProduct

namespace Nightfall.GEv6.InjectionLaw
open Finset Polynomial

theorem inverse_square_finite_sum_le_basel (s : Finset ℕ) :
    ∑ i ∈ s, (1:ℝ)/(i:ℝ)^2 ≤ Real.pi^2/6 := by
  rw [← hasSum_zeta_two.tsum_eq]
  exact hasSum_zeta_two.summable.sum_le_tsum s (fun i _ => by positivity)

/-- Sum the zero-node coefficient inequality at actual finite grid
indices. The coefficient product bound is kept explicit; the Basel
constant is exact. -/
theorem reciprocal_grid_small_argument (s : Finset ℕ) (v : ℕ → ℝ)
    (hz : 0 ∈ s) (hvz : v 0 = 0) (hinj : Set.InjOn v s)
    (p : Polynomial ℝ) (hp : p.natDegree < s.card)
    (hv : ∀ i ∈ s, 0≤p.eval (v i) ∧ p.eval (v i)≤1)
    (x B : ℝ) (hx : 0≤x) (hB : 0≤B)
    (hpos : ∀ i ∈ s.erase 0, 0 < v i)
    (hsmall : ∀ i ∈ s.erase 0, x ≤ v i)
    (hkey : ∀ i ∈ s.erase 0, 2/(v i) ≤ B/(i:ℝ)^2)
    (hprod : ∀ i ∈ s.erase 0, (∏ j ∈ (s.erase i).erase 0, v j / |v i - v j|) ≤ 2) :
    |p.eval x-p.eval 0| ≤ x*B*(Real.pi^2/6) := by
  refine (lagrange_difference_bound s v 0 hz hvz hinj p hp hv x).trans ?_
  calc
    _ ≤ ∑ i ∈ s.erase 0, x*B*(1/(i:ℝ)^2) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := lagrange_zero_node_product_bound s v 0 i hz (Finset.mem_erase.mp hi).1
        hvz (hpos i hi) x hx
        (fun j hj => hsmall j (Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hj).1,
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)⟩)) (hprod i hi)
      refine h.trans ?_
      calc
        _ = x*(2/v i) := by ring
        _ ≤ x*(B/(i:ℝ)^2) := mul_le_mul_of_nonneg_left (hkey i hi) hx
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (inverse_square_finite_sum_le_basel _) (mul_nonneg hx hB)

end Nightfall.GEv6.InjectionLaw
