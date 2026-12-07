import GSPExamples
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas

namespace Nightfall.GSP.Examples
open scoped BigOperators
noncomputable section
variable {K J V : Type} [Field K] [Fintype J] [AddCommGroup V] [Module K V]

abbrev CancelTuple (J V : Type) := V×V×V×(J→V)

def cancelTupleEquiv : CancelTuple J V ≃ CancelState J V where
  toFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
  invFun s := (s.c,s.a,s.b,s.x)
  left_inv := by rintro ⟨c,a,b,x⟩; rfl
  right_inv := by rintro ⟨c,a,b,x⟩; rfl

/-- The literal nilpotent off-identity part of the full cancellation
update, on the original product vector space. -/
def cancelNil : Module.End K (CancelTuple J V) where
  toFun p := (p.2.1+p.2.2.1,∑ j,p.2.2.2 j,-∑ j,p.2.2.2 j,fun _=>p.1)
  map_add' := by
    intro p q
    apply Prod.ext
    · change (p.2.1+q.2.1)+(p.2.2.1+q.2.2.1)=_
      change _=(p.2.1+p.2.2.1)+(q.2.1+q.2.2.1)
      abel
    · apply Prod.ext
      · simp [Finset.sum_add_distrib]
      · apply Prod.ext
        · simp [Finset.sum_add_distrib]; abel
        · rfl
  map_smul' := by
    intro a p
    apply Prod.ext
    · simp [smul_add]
    · apply Prod.ext
      · simp [Finset.smul_sum]
      · apply Prod.ext
        · simp [Finset.smul_sum,smul_neg]
        · rfl

theorem cancelNil_four : (cancelNil (K:=K) (J:=J) (V:=V))^4=0 := by
  apply LinearMap.ext
  intro p
  have h := cancelN_four (cancelTupleEquiv p)
  exact congrArg cancelTupleEquiv.symm h

theorem cancelTupleStep (p : CancelTuple J V) :
    cancelTupleEquiv ((1+cancelNil (K:=K)) p)=cancelStep (cancelTupleEquiv p) := by
  apply CancelState.ext <;> simp [cancelTupleEquiv,cancelNil,cancelStep,add_assoc,sub_eq_add_neg]
  rfl

theorem cancel_pow_iter (m : ℕ) (p : CancelTuple J V) :
    cancelTupleEquiv (((1+cancelNil (K:=K))^m) p)=
      iterStep cancelStep (cancelTupleEquiv p) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,cancelTupleStep,ih]
    rfl

/-- In characteristic ℓ, the exact printed power bound holds on the
actual full cancellation state space. The degenerate vector space is
handled separately; no nonzero branch-count assumption is used. -/
theorem cancel_period_bound [Nontrivial V] (ℓ : ℕ) [CharP K ℓ] (hp : ℓ.Prime)
    (s : CancelState J V) :
    iterStep cancelStep s (ℓ^(Nat.clog ℓ 4))=s := by
  let N : Module.End K (CancelTuple J V) := cancelNil
  letI : Fact ℓ.Prime := ⟨hp⟩
  letI : CharP (Module.End K (CancelTuple J V)) ℓ :=
    charP_of_injective_algebraMap' K ℓ
  have hN : N^4=0 := cancelNil_four
  have hpow : 4≤ℓ^Nat.clog ℓ 4 := Nat.le_pow_clog hp.one_lt 4
  have hzero : N^(ℓ^Nat.clog ℓ 4)=0 := by
    rw [show ℓ^Nat.clog ℓ 4=4+(ℓ^Nat.clog ℓ 4-4) by omega,pow_add,hN,zero_mul]
  have he : (1+N)^(ℓ^Nat.clog ℓ 4)=1 := by
    rw [add_pow_char_pow_of_commute ℓ (Nat.clog ℓ 4) (Commute.one_left N),one_pow,hzero,add_zero]
  have hh := cancel_pow_iter (K:=K) (ℓ^Nat.clog ℓ 4) (cancelTupleEquiv.symm s)
  change cancelTupleEquiv (((1+N)^(ℓ^Nat.clog ℓ 4)) (cancelTupleEquiv.symm s))=_ at hh
  rw [he] at hh
  simpa using hh.symm

end
end Nightfall.GSP.Examples
