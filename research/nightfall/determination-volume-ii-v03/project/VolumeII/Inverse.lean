import VolumeII.Adjoint
namespace VolumeII.Dual
open Plant Arrival Packed Parity Commands Clock Deadline Finset
open Cases (Row)
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 16384

variable {r : Row} {s n k : ℕ} {l : Script}
def weight (r : Row) (k q : ℕ) : T := Packed.read r (156*q+k)

theorem bounds (ok : audit n s l r) :
    valid r ∧ (∀ k < 156, ∀ q, q ∉ Ico 78 n → weight r k q = 0) ∧
    pull r s 0 l = ((diag,0),(diag <<< 1,0)) := by
  simp only [audit,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨?_,?_,ok.2⟩
  · intro i
    have h := congrArg (fun a : ℕ => a.testBit i) ok.1.1.1
    simpa only [Nat.testBit_and,Nat.zero_testBit] using h
  · intro k hk q out
    have h : (r.1 ||| r.2).testBit (156*q+k) = false := by
      by_cases a : q < 78
      · have b := congrArg (fun x : ℕ => x.testBit (156*q+k)) ok.1.2
        rw [Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
          decide_eq_true (show 156*q+k < 156*78 by omega),Bool.and_true,Nat.zero_testBit] at b
        exact b
      · have ge : n ≤ q := by simp only [mem_Ico] at out; omega
        have b := congrArg (fun x : ℕ => x.testBit (156*q+k-156*n)) ok.1.1.2
        rw [Nat.testBit_shiftRight,show 156*n+(156*q+k-156*n) = 156*q+k by omega,
          Nat.zero_testBit] at b
        exact b
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at h
    simp [weight,Packed.read,lane,h.1,h.2]

theorem transpose (h : Pattern) (v : Input) (w : ℕ → T)
    (support : ∀ q, q ∉ Ico 78 n → w q = 0) :
    (∑ q ∈ Ico 78 n, w q * K h v q) =
    ∑ j ∈ range 78, ∑ t ∈ Ico 0 n, w (t+j) * impulse h v t (j:J) := by
  calc
    _ = ∑ q ∈ Ico 78 n, ∑ j ∈ range 78, w q * impulse h v (q-j) (j:J) := by
      apply sum_congr rfl
      intro q m
      have a := (mem_Ico.mp m).1
      rw [K,width,min_eq_left (by omega),sumTo,mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j m
      have a := mem_range.mp m
      let f := fun q => w q * impulse h v (q-j) (j:J)
      calc
        _ = ∑ q ∈ Ico (0+j) (n+j), f q := by
          apply sum_subset
          · intro q mq
            obtain ⟨b,c⟩ := mem_Ico.mp mq
            exact mem_Ico.mpr ⟨by omega,by omega⟩
          · intro q _ out; simp only [support q out,zero_mul]
        _ = _ := by rw [←sum_Ico_add' f];simp [f]

def decode (n : ℕ) (r : Row) (k : ℕ) (x : ℕ → T) :=
  ∑ q ∈ Ico 78 n, weight r k q * x q

theorem left_inverse (f : timed n 0 l) (ok : audit n s l r) (v : Input) (hk : k < 156) :
    decode n r k (K (mask (Commands.normalize l) (survivors s)) v) =
    ∑ j ∈ range 78,
     ((if 2*j=k then (1:T) else 0)*(v (j:J)).1 +
      (if 2*j+1=k then (1:T) else 0)*(v (j:J)).2) := by
  obtain ⟨vr,sup,e⟩ := bounds ok
  rw [decode,transpose _ _ _ (sup k hk)]
  apply sum_congr rfl
  intro j m
  have a : (j:J).val = j := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp m)]
  have eq := (pairing v (j:J) vr hk f
    (show obeys (mask (Commands.normalize l) (survivors s)) s 0 l from fun _ _ => rfl)).2.2
  rw [e] at eq
  dsimp only at eq
  rw [(diag_bit _ hk).1,(diag_bit _ hk).2,a,homogeneous] at eq
  exact eq.symm

theorem recover (f : timed n 0 l) (ok : audit n s l r) (v : Input) (j : J) :
    let x := K (mask (Commands.normalize l) (survivors s)) v
    (decode n r (2*j.val) x, decode n r (2*j.val+1) x) = v j := by
  have lt : j.val < 78 := ZMod.val_lt j
  dsimp only
  rw [left_inverse f ok v (by omega),left_inverse f ok v (by omega)]
  have a := mem_range.mpr lt
  rw [sum_eq_single_of_mem _ a,sum_eq_single_of_mem _ a]
  · simp
  · intro b _ ne
    simp [show 2*b ≠ 2*j.val+1 by omega,ne]
  · intro b _ ne
    simp [show 2*b ≠ 2*j.val by omega,show 2*b+1 ≠ 2*j.val by omega]

theorem sound (hn : 78 ≤ n) (f : timed n 0 l) (ok : audit n s l r) :
    lossless (mask (Commands.normalize l) (survivors s)) n := by
  rw [reduction _ _ hn]
  intro x y e
  funext j
  have a (k : ℕ) : decode n r k (K (mask (Commands.normalize l) (survivors s)) x) =
      decode n r k (K (mask (Commands.normalize l) (survivors s)) y) :=
    sum_congr rfl (fun q m => by rw [e q m])
  rw [←recover f ok x j,←recover f ok y j,a,a]
end VolumeII.Dual
