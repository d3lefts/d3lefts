import Mathlib

/-! Adaptive Spectral Restoration v0.2: arithmetic and finite spectral core.
This module is a scoped first formalization, not the affine-code/tree terminal.
The product influence inequality is a premise of the analytic main theorem. -/
set_option maxHeartbeats 3000000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset

/-- Every primary query costs one; every repair costs at most c times its
rank increment. Primary steps may also increase rank. -/
theorem rank_charge (cost rank primary : ℕ → ℝ) (c : ℝ)
    (hc : 0 ≤ c)
    (hcost : cost 0 = 0) (hrank : rank 0 = 0) (hprimary : primary 0 = 0)
    (hstep : ∀ j, cost (j+1)-cost j ≤
      primary (j+1)-primary j+c*(rank (j+1)-rank j)) :
    ∀ j, cost j ≤ primary j+c*rank j := by
  intro j
  induction j with
  | zero => simp [hcost,hrank,hprimary]
  | succ j ih =>
    have hs := hstep j
    linarith

theorem density_charge (cost rank primary c rho : ℝ)
    (hc : 0 ≤ c) (hslack : 0 < 1-c*rho)
    (hcharge : cost ≤ primary+c*rank) (hdensity : rank ≤ rho*cost) :
    cost ≤ primary/(1-c*rho) := by
  apply (le_div_iff₀ hslack).2
  have h := mul_le_mul_of_nonneg_left hdensity hc
  linarith

/-- A fiber of size m has squared aggregated signed weight at most
m times its squared energy. No independence hypothesis on coefficients. -/
theorem fiber_energy {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i)^2 := by
  classical
  calc
    (∑ i ∈ s, a i)^2 = (∑ i ∈ s, (1 : ℝ) * a i)^2 := by simp
    _ ≤ (∑ i ∈ s, (1 : ℝ)^2) * ∑ i ∈ s, (a i)^2 := by
      exact Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) a
    _ = _ := by simp

theorem fiber_cap {ι : Type*} (s : Finset ι) (a : ι → ℝ) (M : ℝ)
    (hM : (s.card : ℝ) ≤ M) :
    (∑ i ∈ s, a i)^2 ≤ M * ∑ i ∈ s, (a i)^2 := by
  exact (fiber_energy s a).trans (mul_le_mul_of_nonneg_right hM
    (Finset.sum_nonneg fun i hi => sq_nonneg (a i)))

/-- Uniform total influence is between the variance and degree times
variance. Here e contains the squared nonconstant Fourier coefficients. -/
theorem weighted_energy {ι : Type*} (s : Finset ι) (e w : ι → ℝ) (d : ℝ)
    (he : ∀ i ∈ s, 0 ≤ e i) (hw : ∀ i ∈ s, 1 ≤ w i ∧ w i ≤ d) :
    (∑ i ∈ s,e i) ≤ (∑ i ∈ s,w i*e i) ∧
      (∑ i ∈ s,w i*e i) ≤ d*(∑ i ∈ s,e i) := by
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    simpa using mul_le_mul_of_nonneg_right (hw i hi).1 (he i hi)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i hi).2 (he i hi)

/-- The quadratic reciprocal step, including the exact sign needed
to pass from potential drift to a query budget. -/
theorem reciprocal_step (u v k : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hk : 0 ≤ k) (hdrift : v ≤ u-k*u^2) :
    1/u+k ≤ 1/v := by
  have hfac : 0 ≤ 1+k*u := by positivity
  have h := mul_le_mul_of_nonneg_right hdrift hfac
  have hneg : 0 ≤ k^2*u^3 := by positivity
  have hprod : v*(1+k*u) ≤ u := by nlinarith
  have hid : (1/u+k)*u = 1+k*u := by field_simp
  apply (le_div_iff₀ hv).2
  by_contra! hn
  have hstrict := mul_lt_mul_of_pos_right hn hu
  have heq : (1/u+k)*v*u = v*(1+k*u) := by
    calc
      _ = v*((1/u+k)*u) := by ring
      _ = _ := by rw [hid]
  rw [heq, one_mul] at hstrict
  exact (not_lt_of_ge hprod) hstrict

theorem quadratic_potential (u : ℕ → ℝ) (k B : ℝ)
    (hk : 0 ≤ k) (hB : 0 < B)
    (hn : ∀ j, 0 ≤ u j)
    (h0 : u 0 ≤ 1/B)
    (hs : ∀ j, u (j+1) ≤ u j-k*(u j)^2) :
    ∀ j, u j ≤ 1/(B+k*(j : ℝ)) := by
  intro j
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have hd : 0 < B+k*(j : ℝ) := by positivity
    have hd' : 0 < B+k*((j+1 : ℕ) : ℝ) := by positivity
    by_cases hz : u (j+1) = 0
    · rw [hz]
      positivity
    · have hv : 0 < u (j+1) := lt_of_le_of_ne (hn _) (Ne.symm hz)
      have hu : 0 < u j := by
        have h := hs j
        have hp : 0 ≤ k*(u j)^2 := by positivity
        linarith
      have hrec := reciprocal_step (u j) (u (j+1)) k hu hv hk (hs j)
      have hx : B+k*(j : ℝ) ≤ 1/u j := by
        apply (le_div_iff₀ hu).2
        have h := (le_div_iff₀ hd).1 ih
        simpa [mul_comm] using h
      have hsum : B+k*((j+1 : ℕ) : ℝ) ≤ 1/u (j+1) := by
        push_cast
        linarith
      apply (le_div_iff₀ hd').2
      have h := (le_div_iff₀ hv).1 hsum
      simpa [mul_comm] using h

/-- Terminal arithmetic composition for the quadratic case. The
construction of a code-specific tree is deliberately not a premise
hidden as an axiom; it is not yet formalized in this module. -/
theorem quadratic_risk_and_cost
    (u : ℕ → ℝ) (k B M tau cost rank c rho : ℝ) (t : ℕ)
    (hk : 0 ≤ k) (hB : 0 < B) (hM : 0 ≤ M)
    (hn : ∀ j, 0 ≤ u j) (h0 : u 0 ≤ 1/B)
    (hs : ∀ j, u (j+1) ≤ u j-k*(u j)^2)
    (risk : ℝ) (hrisk : risk ≤ M*u t)
    (hbudget : M/(B+k*(t : ℝ)) ≤ tau)
    (hc : 0 ≤ c) (hslack : 0 < 1-c*rho)
    (hcharge : cost ≤ (t : ℝ)+c*rank)
    (hdensity : rank ≤ rho*cost) :
    risk ≤ tau ∧ cost ≤ (t : ℝ)/(1-c*rho) := by
  constructor
  · calc
      risk ≤ M*u t := hrisk
      _ ≤ M*(1/(B+k*(t : ℝ))) :=
        mul_le_mul_of_nonneg_left (quadratic_potential u k B hk hB hn h0 hs t) hM
      _ = M/(B+k*(t : ℝ)) := by ring
      _ ≤ tau := hbudget
  · exact density_charge cost rank (t : ℝ) c rho hc hslack hcharge hdensity

#print axioms rank_charge
#print axioms density_charge
#print axioms fiber_energy
#print axioms fiber_cap
#print axioms weighted_energy
#print axioms reciprocal_step
#print axioms quadratic_potential
#print axioms quadratic_risk_and_cost
end Nightfall.AdaptiveSpectralRestoration
