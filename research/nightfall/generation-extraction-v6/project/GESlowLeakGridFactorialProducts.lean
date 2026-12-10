import Mathlib

namespace Nightfall.GEv6.InjectionLaw
open Finset

theorem grid_rising_factorial_product (a n : ℕ) :
    (∏ k ∈ range n, ((a:ℝ)+(k:ℝ)+1)) * (a.factorial:ℝ) =
      ((a+n).factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ]
      calc
        _ = ((∏ k ∈ range n, ((a:ℝ)+(k:ℝ)+1)) * (a.factorial:ℝ)) *
            ((a:ℝ)+(n:ℝ)+1) := by ring
        _ = _ := by
          rw [ih,Nat.add_succ,Nat.factorial_succ,Nat.cast_mul]
          push_cast
          ring

theorem grid_falling_factorial_product (a n : ℕ) (ha : n ≤ a) :
    (∏ k ∈ range n, ((a:ℝ)-(k:ℝ))) * ((a-n).factorial:ℝ) =
      (a.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hn : n ≤ a := by omega
      have ha' : a-n=(a-(n+1))+1 := by omega
      rw [Finset.prod_range_succ]
      calc
        _ = (∏ k ∈ range n, ((a:ℝ)-(k:ℝ))) * ((a-n).factorial:ℝ) := by
          rw [ha',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
            Nat.cast_sub ha,Nat.cast_add,Nat.cast_one]
          ring
        _ = _ := ih hn

theorem grid_factorial_ratio_product (d i : ℕ) (hi : i≤d) :
    ∏ k ∈ range i, (((d:ℝ)+(k:ℝ)+1)/((d:ℝ)-(k:ℝ))) =
      (((d-i).factorial:ℝ)*((d+i).factorial:ℝ))/(d.factorial:ℝ)^2 := by
  simp_rw [div_eq_mul_inv]
  rw [Finset.prod_mul_distrib]
  have aux (n : ℕ) : (∏ k ∈ range n, ((d:ℝ)-(k:ℝ))⁻¹) =
      (∏ k ∈ range n, ((d:ℝ)-(k:ℝ)))⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.prod_range_succ,Finset.prod_range_succ,ih,mul_inv_rev]
        ring
  rw [aux]
  have h1 := grid_rising_factorial_product d i
  have h2 := grid_falling_factorial_product d i hi
  have hD : (d.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero d)
  have hdi : ((d-i).factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (d-i))
  have hp : (∏ k ∈ range i, ((d:ℝ)-(k:ℝ))) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at h2
    exact hD h2.symm
  field_simp [hD,hdi,hp]
  calc
    _ = ((∏ k ∈ range i, ((d:ℝ)+(k:ℝ)+1))*(d.factorial:ℝ)) * (d.factorial:ℝ) := by ring
    _ = (∏ k ∈ range i, ((d:ℝ)-(k:ℝ))) *
        (((d-i).factorial:ℝ)*((d+i).factorial:ℝ)) := by
      rw [h1,← h2]
      ring

end Nightfall.GEv6.InjectionLaw
