import VolumeII.Inverse
/-! A transposed computation can also certify a collision. Multiplying
a selected block of output coordinates by a single input works over F₃.
Any nonzero coefficient outside that block is irrelevant to these queries. -/
namespace VolumeII.Dual
open Plant Arrival Packed Parity Commands Clock Deadline Finset
open Cases (Row add)
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

def seed (z : Row) : Input :=
  fun j => (Packed.read z (2*j.val),Packed.read z (2*j.val+1))

def select (z : Row) (i j : ℕ) (a : Row) :=
  let r := (a.1 >>> (156*j),a.2 >>> (156*j))
  if z.1.testBit i then r else if z.2.testBit i then r.swap else (0,0)

def applySeed (z : Row) (ab : Row × Row) : ℕ → Row
  | 0 => (0,0)
  | j+1 =>
    add (applySeed z ab j)
      (add (select z (2*j) j ab.1) (select z (2*j+1) j ab.2))

theorem contribution (z : Row) (i j : ℕ) {a : Row} (v : valid a) :
    valid (select z i j a) ∧ ∀ k, Packed.read (select z i j a) k =
      Packed.read a (156*j+k) * Packed.read z i := by
  have t := (shifted v j).1
  have e (k) := (shifted v j).2 0 k
  simp only [Nat.add_zero,Nat.mul_zero,Nat.zero_add] at e
  unfold select
  by_cases p : z.1.testBit i = true
  · rw [ite_eq_left p]
    exact ⟨t,fun k => by rw [e];simp [Packed.read,lane,p]⟩
  rw [ite_eq_right p]
  by_cases q : z.2.testBit i = true
  · rw [ite_eq_left q]
    exact ⟨(negate t).1,fun k => by rw [(negate t).2,e];simp [Packed.read,lane,p,q]⟩
  rw [ite_eq_right q]
  exact ⟨by intro; simp,fun k => by simp [Packed.read,lane,p,q]⟩

theorem product (z : Row) {ab : Row × Row} (v : valid ab.1) (w : valid ab.2) (m : ℕ) :
    valid (applySeed z ab m) ∧ ∀ k, Packed.read (applySeed z ab m) k =
      ∑ j ∈ range m, (Packed.read ab.1 (156*j+k)*Packed.read z (2*j) +
        Packed.read ab.2 (156*j+k)*Packed.read z (2*j+1)) := by
  induction m with
  | zero => exact ⟨by intro;simp [applySeed],fun _ => by simp [applySeed,Packed.read,lane]⟩
  | succ j ih =>
    have a := contribution z (2*j) j v
    have b := contribution z (2*j+1) j w
    have c := Packed.plus a.1 b.1
    have d := Packed.plus ih.1 c.1
    rw [applySeed]
    exact ⟨d.1,fun _ => by rw [d.2,c.2,a.2,b.2,ih.2,sum_range_succ]⟩

def sample (s : ℕ) (l : Script) (r z : Row) := applySeed z (pull r s 0 l) 78
def history (s : ℕ) (l : Script) := mask (Commands.normalize l) (survivors s)

theorem sample_eq {l : Script} {s n k : ℕ} (f : timed n 0 l) (z r : Row) (vr : valid r)
    (hk : k < 156) (supp : ∀ q, q ∉ Ico 78 n → weight r k q = 0) :
    Packed.read (sample s l r z) k = decode n r k (K (history s l) (seed z)) := by
  have pair (j : J) := pairing (seed z) j vr hk f
    (show obeys (history s l) s 0 l from fun _ _ => rfl)
  rw [sample,(product z (pair 0).1 (pair 0).2.1 _).2,decode,transpose _ _ _ supp]
  apply sum_congr rfl
  intro j m
  have a : (j:J).val = j := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp m)]
  have e := (pair (j:J)).2.2
  rw [homogeneous] at e
  change Packed.read _ _ * Packed.read z (2*(j:J).val) +
    Packed.read _ _ * Packed.read z (2*(j:J).val+1) = _ at e
  rw [a] at e
  exact e

end VolumeII.Dual
