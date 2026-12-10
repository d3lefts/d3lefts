import GESlowLeakGridHarmonicSides
import GESlowLeakGridFactorialProducts

namespace Nightfall.GEv6.InjectionLaw
open Finset

private theorem prod_one_through {M : Type} [CommMonoid M] (d : ℕ) (f : ℕ → M) :
    (∏ j ∈ Icc 1 d, f j) = ∏ k ∈ range d, f (k+1) := by
  have hf : gridRight d 0 = Icc 1 d := by
    ext j
    rw [grid_right_mem,Finset.mem_Icc]
    omega
  rw [← hf,gridRight,Nat.sub_zero,Finset.prod_image]
  · simp
  · intro a _ b _ e
    change 0+(a+1)=0+(b+1) at e
    omega

private theorem prod_nat_shift (a d : ℕ) :
    (∏ j ∈ Icc 1 d, ((a:ℝ)+(j:ℝ))) * (a.factorial:ℝ) = (a+d).factorial := by
  rw [prod_one_through]
  push_cast
  rw [show (∏ k ∈ range d, ((a:ℝ)+((k:ℝ)+1))) =
    ∏ k ∈ range d, ((a:ℝ)+(k:ℝ)+1) by simp [add_assoc]]
  exact grid_rising_factorial_product a d

private theorem prod_unit_range (n : ℕ) :
    (∏ k ∈ range n, ((k:ℝ)+1)) = n.factorial := by
  simpa using grid_rising_factorial_product 0 n

theorem grid_unperturbed_products (d i : ℕ) (hi : 1 ≤ i) (hid : i ≤ d) :
    let s := (Icc 1 d).erase i
    ((∏ j ∈ s, (j:ℝ)) * (i:ℝ) = d.factorial) ∧
    ((∏ j ∈ s, |(i:ℝ)-(j:ℝ)|) = ((i-1).factorial:ℝ) * (d-i).factorial) ∧
    ((∏ j ∈ s, ((i:ℝ)+(j:ℝ))) * (2*(i:ℝ)) * (i.factorial:ℝ) = (i+d).factorial) := by
  dsimp
  have hmem : i ∈ Icc 1 d := Finset.mem_Icc.mpr ⟨hi,hid⟩
  refine ⟨?_,?_,?_⟩
  · rw [Finset.prod_erase_mul _ _ hmem,prod_one_through]
    push_cast
    exact prod_unit_range d
  · rw [grid_product_sides d i hi hid]
    have hL : (∏ k ∈ range (i-1), |(i:ℝ)-((i-(k+1):ℕ):ℝ)|) =
        ∏ k ∈ range (i-1), ((k:ℝ)+1) := by
      exact Finset.prod_congr rfl (fun k hk => grid_left_distance i k (Finset.mem_range.mp hk))
    have hR : (∏ k ∈ range (d-i), |(i:ℝ)-((i+(k+1):ℕ):ℝ)|) =
        ∏ k ∈ range (d-i), ((k:ℝ)+1) := by
      exact Finset.prod_congr rfl (fun k _ => grid_right_distance i k)
    rw [hL,hR,prod_unit_range,prod_unit_range]
  · rw [two_mul,Finset.prod_erase_mul _ _ hmem]
    exact prod_nat_shift i d

end Nightfall.GEv6.InjectionLaw
