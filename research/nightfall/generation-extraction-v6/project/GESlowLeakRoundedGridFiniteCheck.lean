import Mathlib

namespace Nightfall.GEv6.InjectionLaw

/-- Exact natural arithmetic, clearing the positive denominators of the
reciprocal-grid coefficient. Nat subtraction is harmless only after the
separate positivity check. -/
def roundedGridTermDen (d i j : ℕ) : ℕ :=
  (max (i*i) (j*j) - min (i*i) (j*j))*d^3 - 2*i*i*j*j

def roundedGridOtherNodes (d i : ℕ) : List ℕ :=
  ((List.range d).map (·+1)).filter (· != i)

def roundedGridFiniteCheck (d i : ℕ) : Bool :=
  let js := roundedGridOtherNodes d i
  js.all (fun j => decide (0<roundedGridTermDen d i j)) &&
    decide ((js.map (fun j => j*j*d^3)).prod ≤
      2*(js.map (roundedGridTermDen d i)).prod)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The bounded part of the repaired coefficient estimate, checked with
kernel reduction of exact Nat arithmetic (not native_decide). -/
theorem rounded_grid_finite_check :
    ∀ d : Fin 190, ∀ i : Fin (d.val+2),
      roundedGridFiniteCheck (d.val+2) (i.val+1)=true := by
  decide

end Nightfall.GEv6.InjectionLaw
