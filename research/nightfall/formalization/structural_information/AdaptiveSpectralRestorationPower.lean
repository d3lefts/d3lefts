import Mathlib

/-! The all-real-exponent drift recurrence in the v0.2 proof. -/
set_option maxHeartbeats 3000000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset

theorem rpow_reciprocal_step (u v k p : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hk : 0 ≤ k) (hp : 0 < p)
    (hdrift : v ≤ u-k*u^(p+1)) :
    u^(-p)+p*k ≤ v^(-p) := by
  have hquot : 0 < v/u := div_pos hv hu
  have hlog := Real.log_le_sub_one_of_pos hquot
  have hmul := mul_le_mul_of_nonneg_left hlog hp.le
  have htan : 1+p*(1-v/u) ≤ (v/u)^(-p) := by
    rw [Real.rpow_def_of_pos hquot]
    have he := Real.add_one_le_exp (Real.log (v/u)*(-p))
    linarith
  have hdiv : v/u ≤ 1-k*u^p := by
    apply (div_le_iff₀ hu).2
    rw [Real.rpow_add hu,Real.rpow_one] at hdrift
    linarith only [hdrift, show (1-k*u^p)*u = u-k*(u^p*u) by ring]
  have hscaled : 1+p*k*u^p ≤ (v/u)^(-p) := by
    have h := mul_le_mul_of_nonneg_left (show k*u^p ≤ 1-v/u by linarith) hp.le
    linarith
  have hprod : u^(-p)*u^p = 1 := by
    rw [← Real.rpow_add hu]
    simp
  have hright : u^(-p)*(v/u)^(-p) = v^(-p) := by
    rw [← Real.mul_rpow hu.le hquot.le]
    congr 1
    field_simp
  have hleft : u^(-p)*(1+p*k*u^p) = u^(-p)+p*k := by
    calc
      _ = u^(-p)+p*k*(u^(-p)*u^p) := by ring
      _ = _ := by rw [hprod,mul_one]
  have h := mul_le_mul_of_nonneg_left hscaled (Real.rpow_nonneg hu.le (-p))
  rwa [hleft,hright] at h

theorem rpow_potential (u : ℕ → ℝ) (k p B : ℝ)
    (hk : 0 ≤ k) (hp : 0 < p) (hB : 0 < B)
    (hn : ∀ j, 0 ≤ u j)
    (h0 : u 0 ≤ B^(-1/p))
    (hs : ∀ j, u (j+1) ≤ u j-k*(u j)^(p+1)) :
    ∀ j, u j ≤ (B+p*k*(j:ℝ))^(-1/p) := by
  have hneg : -p < 0 := by linarith
  have hpower (a : ℝ) (ha : 0 < a) : (a^(-1/p))^(-p) = a := by
    rw [← Real.rpow_mul ha.le]
    have hh : (-1/p)*(-p)=1 := by field_simp
    rw [hh,Real.rpow_one]
  intro j
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have hd : 0 < B+p*k*(j:ℝ) := by positivity
    have hd' : 0 < B+p*k*((j+1:ℕ):ℝ) := by positivity
    by_cases hz : u (j+1) = 0
    · rw [hz]
      exact Real.rpow_nonneg hd'.le _
    · have hv : 0 < u (j+1) := lt_of_le_of_ne (hn _) (Ne.symm hz)
      have hu : 0 < u j := by
        have h := hs j
        have hp0 : 0 ≤ k*(u j)^(p+1) := mul_nonneg hk (Real.rpow_nonneg (hn _) _)
        linarith
      have hr := rpow_reciprocal_step (u j) (u (j+1)) k p hu hv hk hp (hs j)
      have hprev := Real.rpow_le_rpow_of_nonpos hu ih hneg.le
      rw [hpower _ hd] at hprev
      have hnext : B+p*k*((j+1:ℕ):ℝ) ≤ (u (j+1))^(-p) := by
        push_cast
        linarith
      have hgoal : ((B+p*k*((j+1:ℕ):ℝ))^(-1/p))^(-p) ≤ (u (j+1))^(-p) := by
        rw [hpower _ hd']
        exact hnext
      exact (Real.rpow_le_rpow_iff_of_neg (Real.rpow_pos_of_pos hd' _) hv hneg).mp hgoal

/-- Jensen at the actual finite probability average, for the general
exponent used by the adaptive potential. -/
theorem rpow_jensen {Ω : Type*} [Fintype Ω]
    (p x : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hx : ∀ i, 0 ≤ x i) (alpha : ℝ) (ha : 1 ≤ alpha) :
    (∑ i,p i*x i)^alpha ≤ ∑ i,p i*(x i)^alpha := by
  simpa only [smul_eq_mul] using
    (convexOn_rpow ha).map_sum_le (t := (Finset.univ : Finset Ω)) (w := p) (p := x)
      (fun i _ => hp i) h1 (fun i _ => (show x i ∈ Set.Ici (0:ℝ) from hx i))

#print axioms rpow_reciprocal_step
#print axioms rpow_potential
#print axioms rpow_jensen
end Nightfall.AdaptiveSpectralRestoration
