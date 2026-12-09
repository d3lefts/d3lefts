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

def roundedGridDayCheck (v : ℕ) : Bool :=
  (List.range (v+2)).all (fun j => roundedGridFiniteCheck (v+2) (j+1))

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- The largest bounded integer row, isolated from unrelated values
to measure pure-kernel reduction separately. -/
theorem rounded_grid_last_day : roundedGridDayCheck 61 = true := by rfl

end Nightfall.GEv6.InjectionLaw
