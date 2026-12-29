import VolumeII.Margins
namespace VolumeII.Supply
def radius (v : Nat) (a b : Risk) : Rat :=
  let x := (a.1 - b.1) * (if v == 0 then 2 else 1)
  let y := (a.2 - b.2) * (if v == 0 then 1 else 2)
  let e := (max x (-x)) + (max y (-y))
  if e == 0 then 1 else min 1 (-(x+y) / e)

def radiiOn (table : Table) : Bool := expectedRadii.zipIdx.all fun ((k,r,p,q),v) =>
  let a := table[v]![k]!
  radius v a (23/100,23/100) == p && radius v a table[v]![r]! == q &&
    (panels 63 3).all fun m => m == k || decide (q ≤ radius v a table[v]![m]!)

def radii := radiiOn table
#guard radii
end VolumeII.Supply
