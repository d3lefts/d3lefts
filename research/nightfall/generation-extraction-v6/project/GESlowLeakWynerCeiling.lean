import GESlowLeakObservationCost

namespace Nightfall.GEv6
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.RowBound
noncomputable section

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

def slowLeakWynerA (d : ℕ) (τ : ℝ) : ℝ :=
  (Real.pi ^ 2 * (d : ℝ) ^ 2 / 2) / (2 * gam d τ)

def slowLeakWynerB (d : ℕ) (τ : ℝ) : ℝ :=
  1 / (etaC d τ ^ 2 * w0C (Real.pi ^ 2 * (d : ℝ) ^ 2 / 2) d τ)

def slowLeakPrefactor (d : ℕ) (δ : ℝ) : ℝ :=
  1+4*(slowLeakWynerA d (δ^2/8) + slowLeakWynerB d (δ^2/8))/δ

/-- The rounded mean-square Wyner bound at the literal manuscript depth.
The slack in the prefactor accounts for the strict surrogate J+1
and ensures the rounded depth is positive. -/
theorem slow_leak_literal_wyner_depth [Nonempty A]
    (p : (I → A) → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (J : ℝ) (hJ : 0 ≤ J) (hCW : wynerGen p ≤ J) :
    ObservationCostAt p d δ ⌈slowLeakPrefactor d δ * (1+J)⌉₊ := by
  let τ := δ^2/8
  let ε := Real.sqrt (δ/2)
  let q := ⌈slowLeakPrefactor d δ * (1+J)⌉₊
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 1 := by dsimp [τ]; nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε2 : ε^2 = δ/2 := Real.sq_sqrt (by positivity)
  have hA : 0 ≤ slowLeakWynerA d τ := by
    unfold slowLeakWynerA
    have hg := gam_pos d τ hτ
    positivity
  have hB : 0 ≤ slowLeakWynerB d τ := by
    unfold slowLeakWynerB etaC w0C
    have hg := gam_pos d τ hτ
    positivity
  have hP : 0 < slowLeakPrefactor d δ := by
    unfold slowLeakPrefactor
    change 0 < 1+4*(slowLeakWynerA d τ + slowLeakWynerB d τ)/δ
    positivity
  have hL : slowLeakPrefactor d δ * (1+J) ≤ (q:ℝ) := Nat.le_ceil _
  have hq' : (0:ℝ) < q := lt_of_lt_of_le (by positivity) hL
  have hq : 0 < q := by exact_mod_cast hq'
  apply wyner_general_observation_cost p hp0 hp1 d hd τ hτ hτ1 ε hε q hq (J+1) (by linarith) δ
  have hsum : slowLeakWynerA d τ + (J+1)*slowLeakWynerB d τ ≤
      slowLeakPrefactor d δ * (1+J) * (δ/4) := by
    unfold slowLeakPrefactor
    change slowLeakWynerA d τ + (J+1)*slowLeakWynerB d τ ≤
      (1+4*(slowLeakWynerA d τ + slowLeakWynerB d τ)/δ)*(1+J)*(δ/4)
    have he : (1+4*(slowLeakWynerA d τ + slowLeakWynerB d τ)/δ)*(1+J)*(δ/4) =
      (1+J)*(δ/4 + slowLeakWynerA d τ + slowLeakWynerB d τ) := by
      field_simp
      <;> ring
    rw [he]
    nlinarith only [mul_nonneg hJ hA,mul_nonneg (show 0 ≤ 1+J by positivity) (show 0 ≤ δ/4 by positivity)]
  have hdiv : (slowLeakWynerA d τ + (J+1)*slowLeakWynerB d τ)/(q:ℝ) ≤ δ/4 :=
    (div_le_iff₀ hq').2 (hsum.trans ((mul_le_mul_of_nonneg_right hL (show 0 ≤ δ/4 by positivity)).trans_eq (mul_comm (q:ℝ) (δ/4))))
  have htail : τ/(δ/2) = δ/4 := by
    apply (div_eq_iff (show δ/2 ≠ 0 from ne_of_gt (half_pos hδ))).2
    dsimp [τ]
    ring
  rw [hε2,htail]
  have he : (J+1) / (etaC d τ ^ 2 * w0C (Real.pi ^ 2 * (d : ℝ) ^ 2 / 2) d τ) =
    (J+1)*slowLeakWynerB d τ := by rw [slowLeakWynerB,div_eq_mul_inv,one_div]
  rw [he]
  change (slowLeakWynerA d τ + (J+1)*slowLeakWynerB d τ)/(q:ℝ) + δ/4 + δ/2 ≤ δ
  linarith

end
end Nightfall.GEv6
