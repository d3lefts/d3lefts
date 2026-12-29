import VolumeII.Experiment
/-! Exact integer joint masses followed by rational conditional variances.
No risk, decision, or radius from a result table is an input to this computation. -/
namespace VolumeII.Supply
open Cases
abbrev Risk := Rat × Rat
def sign (v i : Nat) : Int := if v.testBit i then 1 else -1

def prior (v x : Nat) : Int :=
  let z := fun j => sign x 0 * sign x j
  (2+z 1) * (if v==3 then 3+2*z 2 else 4+3*z 2) *
    (3+z 3) * (3+2*z 4) * (2+z 5)

def channel (v i : Nat) : Int × Int :=
  match i with
  | 0 => (4,5) | 1 => (9,10) | 2 => if v < 2 then (3,4) else (1,2)
  | 3 => (4,5) | 4 => (7,8) | _ => (2,3)

def scores (x : Nat) : Int × Int :=
  let z := sign x
  (3*z 1*z 2 + 2*z 0*z 2 + 2*z 1, (3*z 3+3*z 1+2*z 5)*z 4)

def masks := List.range 64
def contains (s m : Nat) := s &&& m == m
def panels (s k : Nat) := masks.filter fun m => contains s m && pop m ≤ k

def risk (v s : Nat) : Risk := Id.run do
  let ids := (List.range 6).filter fun i => s.testBit i
  let mut total : Int := 0
  let mut th : Rat := 0
  let mut co : Rat := 0
  for y in masks do
    if !contains s y then continue
    let mut m : Int := 0
    let mut b : Int := 0
    let mut c : Int := 0
    let mut d : Int := 0
    let mut e : Int := 0
    for x in masks do
      let mut p := prior v x
      for i in ids do
        let (n,k) := channel v i
        p := p*(k+n*sign x i*sign y i)
      let (u,w) := scores x
      m := m+p
      b := b+p*u
      c := c+p*u*u
      d := d+p*w
      e := e+p*w*w
    total := total+m
    th := th + ((c*m-b*b : Int) : Rat)/m
    co := co + ((e*m-d*d : Int) : Rat)/m
  return (th/(49*total),co/(64*total))

def mix (v : Nat) (a : Risk) (x y : Rat) :=
  let p := if v==0 then 2*x else x
  let q := if v==0 then y else 2*y
  (p*a.1+q*a.2)/(p+q)
def nominal (v : Nat) (a : Risk) := mix v a 1 1
def worst (v : Nat) (a : Risk) := max (mix v a 11 9) (mix v a 9 11)
def table := ((List.range 4).map fun v => (masks.map (risk v)).toArray).toArray
abbrev Table := Array (Array Risk)
def solveOn (table : Table) (s : Nat) : Rat := Id.run do
  let pool := panels s 3
  let mut d := pool.map fun m => (m,nominal 0 table[0]![m]!)
  for v in [1:4] do
    d := pool.map fun m =>
      let opts := d.map fun (b,c) => c + (pop (m ^^^ b) : Rat)/1000
      (m,nominal v table[v]![m]! + opts.foldl min 10)
  return (d.map Prod.snd).foldl min 10

def criteriaOn (table : Table) : Bool := Id.run do
  for v in [:4] do
    let win := if v == 0 then 22 else 26
    let r := nominal v table[v]![win]!
    if r > 23/100 then return false
    let mut changed := 0
    for m in masks do
      let a := table[v]![m]!
      if pop m ≤ 3 then
        if m != win && nominal v a ≤ r then return false
        if v == 3 && mix v a 11 9 ≤ 23/100 then return false
        if 0 < v then
          let b := table[v-1]![m]!
          if a.1 != b.1 then changed := changed+1
          if a.2 != b.2 then changed := changed+1
      if v == 3 && (decide (worst v a ≤ 23/100) != (contains m 26 && m != 26)) then return false
      if (contains m 26 && m != 26) && worst v a > 23/100 then return false
    if changed != [0,0,30,56][v]! then return false
  return true

def tradeOn (solve : Nat → Rat) : Bool := Id.run do
  let costs := (masks.map solve).toArray
  let champions := [0,2,18,26,30,31,63]
  for m in masks do
    if costs[m]! < costs[champions[pop m]!]! then return false
    if m != 30 && costs[m]! + (pop m : Rat)/100 ≤ costs[30]! + 4/100 then return false
  return costs[30]! == costs[63]! && 2*costs[2]! > costs[0]! + costs[18]!
def solve := solveOn table
def criteria := criteriaOn table
def trade := tradeOn solve
end VolumeII.Supply
open VolumeII.Supply
#guard criteria
#guard trade
