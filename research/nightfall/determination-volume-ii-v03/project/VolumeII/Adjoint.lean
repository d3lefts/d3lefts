import VolumeII.Dual
import VolumeII.Clock
/-! The adjoint identity for one branch. A gap acts by a shear.
An effective call changes the first coefficient from A to L − A.
The passive step adds A to the second coefficient. -/
namespace VolumeII.Dual
open Plant Arrival Packed Parity Commands Clock Deadline Finset
open Cases (Row add)
set_option maxHeartbeats 1600000

def reflectAt (r a : Row) (s t : ℕ) (i : Label) :=
  if s.testBit i.val then
    mix (gate i) a (add (r.1 >>> (156*t), r.2 >>> (156*t)) a.swap)
  else a

variable {r a : Row} {s u n t k : ℕ} {i : Label} {l : Script} {h : Pattern}

theorem reflected (vr : valid r) (va : valid a)
    (j : J) (hk : k < 156)
    (hit : h t j = true ↔ s.testBit i.val = true ∧ i ∈ Network.contacts j) :
    valid (reflectAt r a s t i) ∧
    Packed.read (reflectAt r a s t i) (156*j.val+k) =
    if h t j then Packed.read r (156*(t+j.val)+k) - Packed.read a (156*j.val+k)
    else Packed.read a (156*j.val+k) := by
  have z := shifted vr t
  have na := negate va
  have p := Packed.plus z.1 na.1
  have m := mixing (gate i) va p.1
  unfold reflectAt
  split
  next active =>
    refine ⟨m.1,?_⟩
    rw [m.2,gate_bit _ _ hk,p.2,z.2,na.2]
    simp [hit,active,sub_eq_add_neg]
  next off => exact ⟨va,by simp [hit,off]⟩

theorem pairing (v : Input) (j : J) (vr : valid r) (hk : k < 156)
    (f : timed n u l) (b : obeys h s u l) :
    valid (pull r s u l).1 ∧ valid (pull r s u l).2 ∧
    Packed.read (pull r s u l).1 (156*j.val+k)*homogeneous h v j u +
    Packed.read (pull r s u l).2 (156*j.val+k)*(v j).2 =
    ∑ t ∈ Ico u n, Packed.read r (156*(t+j.val)+k) * impulse h v t j := by
  induction l generalizing u with
  | nil =>
    have z : valid (0,0) := by intro;simp
    refine ⟨z,z,?_⟩
    simp only [pull,Packed.read,lane,Nat.zero_testBit,Bool.false_eq_true,ite_false,zero_mul,add_zero]
    symm
    apply sum_eq_zero
    intro t m
    have e : h t j = false := by rw [b t (mem_Ico.mp m).1];simp [mask,coeff,Commands.normalize]
    simp [impulse,e]
  | cons p l ih =>
    obtain ⟨t,i⟩ := p
    obtain ⟨no,hit,tail⟩ := Clock.advance f b j
    simp only [timed,Bool.and_eq_true,decide_eq_true_eq] at f
    obtain ⟨va,vb,eq⟩ := ih f.2 tail
    let a := (pull r s (t+1) l).1
    let d := (pull r s (t+1) l).2
    let c := reflectAt r a s t i
    have vc := reflected vr va j hk hit
    have plus1 := Packed.plus va vb
    have prod := scaling (t-u) vc.1
    have plus2 := Packed.plus plus1.1 prod.1
    have step : pull r s u ((t,i)::l) = (c,add (add a d) (times (t-u) c)) := by
      rw [pull]; rfl
    rw [step]
    refine ⟨vc.1,plus2.1,?_⟩
    change Packed.read c _ * _ + Packed.read (add (add a d) (times (t-u) c)) _ * _ = _
    rw [isolate _ _ (fun a => Packed.read r (156*(a+j.val)+k)) f.1.1 f.1.2 no,←eq,
      plus2.2,plus1.2,prod.2,vc.2,homogeneous,impulse,drift v j f.1.1 no]
    cases h t j <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> ring

end VolumeII.Dual
