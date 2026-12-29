import VolumeII.Cases
/-!
Ordered circuit. A trit vector is represented by two disjoint sets of positions
carrying +1 and -1. A call mask uses bit (label - 1). A simultaneous burst
is handled in order, including cancellation of adjacent equal-time hits.
-/
namespace VolumeII.Cases

def bit (i : Nat) := 1 <<< (i-1)
def pop (x : Nat) := ((List.range 9).filter (fun k => x.testBit k)).length
def liveMasks := (List.range 256).filter (fun x => 4 ≤ pop x)
def fours := liveMasks.filter (fun x => pop x == 4)

def circuit : Array Nat := Id.run do
  let mut e := #[31,227]
  for a in [1:10] do
    for b in [a+1:10] do
      for c in [b+1:10] do
        let t := bit a ||| bit b ||| bit c
        if t &&& 31 != 0 && t &&& 227 != 0 then e := e.push (511 ^^^ t)
  return e

def wiringTest : Bool :=
  circuit.size == 78 && circuit[2]! == 504 && liveMasks.length == 163 && fours.length == 70 &&
  circuit.all (fun e => 5 ≤ pop (e &&& 255)) &&
  (List.range 256).all (fun s => pop s != 5 || circuit.any (fun e => e &&& 255 == s)) &&
  (circuit.filter (fun e => e &&& 284 == 0)) == #[227] &&
  (circuit.filter (fun e => pop (e &&& 15) % 2 == 1)).size == 42

abbrev Row := Nat × Nat

def add (r s : Row) : Row :=
  let p := r.1 ||| r.2
  let q := s.1 ||| s.2
  (((r.1 ^^^ (r.1 &&& q)) ||| (s.1 ^^^ (s.1 &&& p))) ||| (r.2 &&& s.2),
   ((r.2 ^^^ (r.2 &&& q)) ||| (s.2 ^^^ (s.2 &&& p))) ||| (r.1 &&& s.1))

def single (j v : Nat) : Row :=
  if v == 1 then (1 <<< j,0) else if v == 2 then (0,1 <<< j) else (0,0)

/-- Eliminate in descending column order. A normalized stored row has leading
coefficient -1. At each nonterminal iteration the largest bit disappears. -/
def insertRow (basis : Array Row) (row : Row) : Array Row × Bool := Id.run do
  let mut r := row
  for _ in [:basis.size] do
    let bits := r.1 ||| r.2
    if bits == 0 then return (basis,false)
    let j := bits.log2
    if r.2.testBit j then r := r.swap
    let pivot := basis[j]!
    if pivot == (0,0) then return (basis.set! j r.swap,true)
    r := add r pivot
  return (basis,false)

/-- Arrival matrix after eliminating the first rotation. -/
def arrivals (T : Nat) (w : Word) (live : Nat) : Array Row := Id.run do
  let mut rows := Array.replicate (T-78) ((0,0) : Row)
  for j in [:78] do
    let active := circuit[j]! &&& live
    let mut u := 1
    let mut v := 0
    let mut last := 0
    for (t,i) in w do
      if active &&& bit i != 0 then
        v := (v + t - last) % 3
        last := t
        let q := t+j
        if 78 ≤ q && q < T then
          let d := add (single (2*j) u) (single (2*j+1) v)
          rows := rows.modify (q-78) (fun r => add r d)
        u := 3-u
        v := (3-v)%3
  return rows

/-- Return rank, rank one tick earlier and first full passive count (zero if absent). -/
def ranks (T : Nat) (w : Word) (live : Nat) : Nat × Nat × Nat := Id.run do
  let mut b := Array.replicate 156 ((0,0) : Row)
  let mut rank := 79
  let mut prev := rank
  let mut tick := 78
  for row in arrivals T w live do
    tick := tick+1
    prev := rank
    let (a,ok) := insertRow b row
    b := a
    if ok then rank := rank+1
    if rank == 235 then return (rank, if tick == T then prev else rank, tick)
  return (rank,prev,0)

def legal (T : Nat) (w : Word) : Bool :=
  w.all (fun (t,i) => t < T && 0 < i && i ≤ 8) &&
  (w.zip w.tail).all (fun (a,b) => a.1 ≤ b.1)

def burst : Word := [78,78,78,78,157,157,157,157].zip [1,2,3,4,1,2,3,4]

def announcedTest : Bool :=
  announced.length == 70 && fours.all (fun m => announced.any (fun x => x.1 == m)) &&
  announced.all fun (m,w) => legal 234 w && w.length == 8 &&
    w.all (fun a => bit a.2 &&& m != 0) && ranks 234 w m == (235,234,234)

def fixedTest (T : Nat) (w : Word) (critical : Nat) : Bool := Id.run do
  if !legal T w then return false
  let mut n := 0
  for m in liveMasks do
    let (r,s,_) := ranks T w m
    if r != 235 || s < 234 then return false
    if s == 234 then n := n+1
  return n == critical

def deadlines : Bool :=
  fixed.length == 6 &&
  (fixed.zip [(16,256,2),(17,250,2),(18,248,1),(19,241,6),(20,239,4),(21,237,16)]).all
   fun ((t,w),(n,T,c)) => w.length == n && t == T && fixedTest t w c

def strip (x : Nat) := x &&& (x-1)
def tooMany (x : Nat) := strip (strip (strip (strip x))) != 0

def blocks (e : Nat) (xs : List Nat) : Nat := Id.run do
  if xs.isEmpty then return 0
  let mut seen := 0
  let mut n := 1
  for i in xs do
    let m := bit i &&& e
    if tooMany (seen ||| m) then
      n := n+1
      seen := m
    else seen := seen ||| m
  return n

def scans (xs : List Nat) : Nat := Id.run do
  let mut seen := 0
  let mut n := 0
  for i in xs do
    seen := seen ||| bit i
    if seen == 255 then
      n := n+1
      seen := bit i
  return n

def waits (w : Word) := w.foldl (fun t x => t+78+(x.1+3-t%3)%3) 78
def changes : Bool := Id.run do
  if moving.length != 6 then return false
  for (w,z) in moving.zipIdx do
    if w.length != [16,23,34,44,54,62][z]! ||
        waits w != [1327,1874,2750,3551,4331,4920][z]! then return false
    if !w.all (fun (p,i) => p<3 && 1≤i && i≤8) then return false
    for a in [:3] do
      let xs := (w.filter (fun p => p.1 != a)).map Prod.snd
      if z < 5 && scans xs ≤ z then return false
      if z == 5 && scans xs != (if a == 2 then 6 else 5) then return false
      if !(circuit.all fun e => blocks e xs > z+1) then return false
  return true

def messages : Bool := rosters.length == 5 && rosters.zipIdx.all fun (rs,j) =>
  rs.length == [70,20,7,5,1][j]! && rs.all (fun m => m < 256 && pop m == j+4) &&
  fours.all fun m => rs.any fun r => r &&& m == m
end VolumeII.Cases
