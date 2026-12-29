import VolumeII.Supply
/-! Eliminate the six latent signs by successive two-term sums. The two
scores are shifted by 7 and 8 to use nonnegative integer moments.
Conditional variance is invariant under these shifts. -/
namespace VolumeII.ExactRisk
open Supply
abbrev Moments := Nat × Nat × Nat × Nat × Nat

def leaf (v x : Nat) : Moments :=
  let p := (prior v x).toNat
  let a := ((scores x).1+7).toNat
  let b := ((scores x).2+8).toNat
  (p,p*a,p*a*a,p*b,p*b*b)

def merge (p q : Nat) (u w : Moments) : Moments :=
  (p*u.1+q*w.1,p*u.2.1+q*w.2.1,p*u.2.2.1+q*w.2.2.1,
   p*u.2.2.2.1+q*w.2.2.2.1,p*u.2.2.2.2+q*w.2.2.2.2)

def joint (v : Nat) : Nat → Nat → Nat → Nat → Moments
  | 0,x,_,_ => leaf v x
  | i+1,x,s,y =>
    let low := joint v i x (s % (1 <<< i)) (y % (1 <<< i))
    let high := joint v i (x + (1 <<< i)) (s % (1 <<< i)) (y % (1 <<< i))
    let c := channel v i
    let p := (c.2+c.1).toNat
    let q := (c.2-c.1).toNat
    if s.testBit i then
      if y.testBit i then merge q p low high else merge p q low high
    else merge 1 1 low high

/-- Unreduced fractions use a common denominator for the two losses. -/
abbrev Losses := Nat × Nat × Nat × Nat
def accumulate (v s : Nat) (r : Losses) (y : Nat) : Losses :=
  let z := joint v 6 0 s y
  let m := z.1
  let a := z.2.2.1*m-z.2.1*z.2.1
  let b := z.2.2.2.2*m-z.2.2.2.1*z.2.2.2.1
  (r.1+m,r.2.1*m,r.2.2.1*m+a*r.2.1,r.2.2.2*m+b*r.2.1)

def totals (v s : Nat) : Losses :=
  (masks.filter (contains s)).foldl (accumulate v s) (0,1,0,0)

def variance (v s : Nat) : Risk :=
  let x := totals v s
  let z := x.1*x.2.1
  ((x.2.2.1 : Rat)/(49*z),(x.2.2.2 : Rat)/(64*z))
end VolumeII.ExactRisk
