import VolumeII.Arrival
/-! A sound proof checker for the timing witnesses. A packed equation consists
of two disjoint masks for coefficients +1 and -1. -/
namespace VolumeII.Packed
open Plant Deadline Finset
open Cases (Row add)

def lane (a b : Bool) : T := if a then 1 else if b then -1 else 0
def read (r : Row) (k : ℕ) := lane (r.1.testBit k) (r.2.testBit k)
def valid (r : Row) := ∀ k, (r.1.testBit k && r.2.testBit k) = false
def unit (k : ℕ) : Row := (2^k,0)
def dot (v : Input) (r : Row) : T :=
  ∑ j ∈ range 78, (read r (2*j)*(v (j:J)).1 + read r (2*j+1)*(v (j:J)).2)

theorem lanes (a b c d : Bool) (h : (a && b) = false) (g : (c && d) = false) :
    let x := ((a ^^ (a && (c || d))) || (c ^^ (c && (a || b)))) || (b && d)
    let y := ((b ^^ (b && (c || d))) || (d ^^ (d && (a || b)))) || (a && c)
    (x && y) = false ∧ lane x y = lane a b + lane c d := by
  revert a b c d; decide

theorem plus {r s : Row} (v : valid r) (w : valid s) :
    valid (add r s) ∧ ∀ k, read (add r s) k = read r k + read s k := by
  constructor <;> intro k <;>
    simp only [read,add,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]
  · exact (lanes _ _ _ _ (v k) (w k)).1
  · exact (lanes _ _ _ _ (v k) (w k)).2

theorem negate {r : Row} (v : valid r) :
    valid r.swap ∧ ∀ k, read r.swap k = -read r k := by
  constructor
  · intro k;simpa [Bool.and_comm] using v k
  · intro k
    exact (show ∀ a b : Bool, (a && b) = false → lane b a = -lane a b by decide) _ _ (v k)

def means (x : Input) (r : Row) (t : T) := valid r ∧ dot x r = t
variable {x : Input} {r s : Row} {a b : T}

theorem means.plus (p : means x r a) (q : means x s b) :
    means x (add r s) (a+b) := by
  obtain ⟨v,h⟩ := Packed.plus p.1 q.1
  refine ⟨v,?_⟩
  rw [←p.2,←q.2]
  unfold dot
  rw [←sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [h,h];ring

theorem means.neg (p : means x r a) : means x r.swap (-a) := by
  obtain ⟨v,h⟩ := negate p.1
  refine ⟨v,?_⟩
  rw [←p.2]
  unfold dot
  rw [←sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [h,h];ring

theorem zero (v : Input) : means v (0,0) 0 := by
  constructor
  · intro; simp
  · simp [dot,read,lane]
theorem atom (k i : ℕ) : read (unit k) i = if k=i then 1 else 0 := by
  simp [read,lane,unit,Nat.testBit_two_pow]

theorem basis (v : Input) {j : ℕ} (l : j < 78) :
    means v (unit (2*j)) (v (j:J)).1 ∧ means v (unit (2*j+1)) (v (j:J)).2 := by
  constructor <;> constructor
  · intro; simp [unit]
  · unfold dot
    rw [sum_eq_single_of_mem j (mem_range.mpr l)]
    · simp [atom]
    · intro i _ n
      simp [atom,Ne.symm n, show 2*j ≠ 2*i+1 by omega]
  · intro; simp [unit]
  · unfold dot
    rw [sum_eq_single_of_mem j (mem_range.mpr l)]
    · simp [atom]
    · intro i _ n
      simp [atom,show 2*j+1 ≠ 2*i by omega,Ne.symm n]
end VolumeII.Packed
