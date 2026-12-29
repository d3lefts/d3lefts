import Std
/-! Chapter 23. Generate the increasing predicates by splitting on the last
coordinate. Different predicates may induce the same service table. Every
admissible column is offered to the feedback tree. -/
namespace VolumeII.Panel
def nextLayer (t : Nat) (xs : List Nat) : List Nat :=
  xs.flatMap fun down => xs.filterMap fun up =>
    if down &&& up == down then some (down ||| (up <<< (1 <<< t))) else none
def increasing (n : Nat) := (List.range n).foldl (fun xs t => nextLayer t xs) [0,1]

def bits := (1 <<< 1024 : Nat)-1
def count (x : Nat) : Nat :=
  let a := bits / 3
  let b := bits / 5
  let c := bits / 17
  let d := bits / 257
  let p := (x &&& a) + ((x >>> 1) &&& a)
  let q := (p &&& b) + ((p >>> 2) &&& b)
  let r := (q &&& c) + ((q >>> 4) &&& c)
  ((r &&& d) + ((r >>> 8) &&& d)) % 65535

abbrev Query := Nat × Nat × Nat
def queries (n : Nat) : List Query :=
  (List.range (1 <<< n)).flatMap fun w =>
    let k := count w
    (List.range ((k+1)/2)).flatMap fun t =>
      (List.range (k-2*t)).map fun s => (w,s,t)

def erosion (n w b : Nat) : Nat :=
  (List.range (1 <<< n)).foldl (fun r v =>
    if w &&& v == v && count (w ^^^ v) ≤ b then r ||| (1 <<< v) else r) 0

def indices {α : Type} (l : List α) (p : α → Bool) :=
  l.zipIdx.foldl (fun x a => if p a.1 then x ||| (1 <<< a.2) else x) 0
def rows (n : Nat) (qs : List Query) : List Nat :=
  let masks (f : Nat → Nat → Nat) := qs.map fun (w,s,t) => erosion n w (f s t)
  let left := masks (fun s _ => s)
  let right := masks (fun s t => s+2*t)
  let test := fun (a : List Nat) (r : Nat) => indices a (fun m => m &&& r == m)
  let family := increasing n
  let just := (family.map (test left)).eraseDups
  let measure := ((family.filter fun a => !a.testBit 0).map (test right)).eraseDups
  (Std.HashSet.ofList (just.flatMap fun a => measure.map fun b => a &&& b)).toList.mergeSort

def essentials (rs : List Nat) (q : List Query) :=
  let all := Std.HashSet.ofList rs
  let zeroLoss := indices q (fun a => a.2.1 == 0)
  let forced := indices (List.range q.length) fun i => rs.any fun r => all.contains (r ^^^ (1 <<< i))
  forced == zeroLoss && (Std.HashSet.ofList (rs.map (· &&& forced))).size == rs.length

abbrev Cache := Std.HashMap (Nat × Nat) Bool
def splits (S : Nat) (cols : List Nat) (cap : Nat) : List (Nat × Nat × Nat) := Id.run do
  let mut pool := #[]
  let n := count S
  for col in cols do
    let r := S &&& col
    if r == 0 || r == S then continue
    let a := count r
    let b := n-a
    if a ≤ cap && b ≤ cap then
      pool := pool.push (if a ≥ b then (a,r,S ^^^ r) else (b,S ^^^ r,r))
  return pool.toList.eraseDups.mergeSort (fun a b => decide (a.1 ≤ b.1))

def can (cols : List Nat) : Nat → Nat → StateM Cache Bool
  | 0,S => pure (S &&& (S-1) == 0)
  | d+1,S => do
    if S &&& (S-1) == 0 then return true
    if let some a := (← get).get? (d+1,S) then return a
    let mut v := false
    if count S ≤ 1 <<< (d+1) then
      for (_,a,b) in splits S cols (1 <<< d) do
        if ← can cols d a then
          if ← can cols d b then
            v := true
            break
    modify (fun z => z.insert (d+1,S) v)
    return v

def analyze (n expected fixed depth : Nat) : Bool :=
  let q := queries n
  let rs := rows n q
  let full := (1 <<< rs.length : Nat)-1
  let cols := (List.range q.length).map fun i => indices rs (·.testBit i)
  let (p,h) := (can cols (depth-1) full).run {}
  rs.length == expected && rs.length < 1024 && count full == rs.length &&
    count (indices q (fun a => a.2.1 == 0)) == fixed && essentials rs q &&
    !p && ((can cols depth full).run h).1

def allTables := analyze 1 2 1 1 && analyze 2 5 3 3 &&
  analyze 3 36 8 6 && analyze 4 989 20 13
end VolumeII.Panel
