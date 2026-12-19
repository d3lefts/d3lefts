/-
Integration target only: build inside the pinned external 4.36.0 workspace
after porting the local shifted-prime-zeta files to that Mathlib version.
Do not label this file kernel-checked until the composed build succeeds.
-/
import ShiftedLocalLift
import Theorems.Riemann

open Complex
namespace Nightfall.PrimeZeta

theorem shiftedPrimeSeries_local_lift_iff_not_squarefree
    (s : ℂ) (hs : s.im ≠ 0) (a : ℝ) (ha : 0 < a)
    (hsa : a < (s+1).re) (N : ℕ) (hN : 2 ≤ (N:ℝ)*a)
    (n : ℕ) (hn : n ≠ 0) (hz : riemannZeta ((n:ℂ)*(s+1)) = 0) :
    HasShiftedHolomorphicLocalLift s ↔ ¬Squarefree n :=
  shiftedPrimeSeries_local_lift_iff_not_squarefree_of_RH
    Theorems.riemannHypothesis s hs a ha hsa N hN n hn hz

#print axioms Theorems.riemannHypothesis
#print axioms shiftedPrimeSeries_local_lift_iff_not_squarefree
end Nightfall.PrimeZeta
