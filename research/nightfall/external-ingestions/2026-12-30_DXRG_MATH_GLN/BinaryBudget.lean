import Init

namespace Nightfall.DXRG

/-- An exact dynamic-programming table for compositions by binary 4/10
    transfer. C_1 = 1; each next entry minimizes max(4C_a,10C_b). -/
def table : Nat → Array Nat
  | 0 => #[0]
  | 1 => #[0, 1]
  | n+2 =>
    let old := table (n+1)
    let entries := (List.range (n+1)).map fun i =>
      max (4 * old[i+1]!) (10 * old[n+1-i]!)
    old.push (entries.foldl min (10 ^ (n+2)))

theorem c3 : (table 3)[3]! = 40 := by decide
theorem c8 : (table 8)[8]! = 640 := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem c32 : (table 32)[32]! = 25600 := by decide

#print axioms c3
#print axioms c8
#print axioms c32
end Nightfall.DXRG
