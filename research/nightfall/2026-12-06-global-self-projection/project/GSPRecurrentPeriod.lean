import GSPManuscriptExampleEndpoints
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Log

namespace Nightfall.GSP.Examples
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.AffineInformation
noncomputable section

/-- A finite bijection preserves the uniform probability law exactly,
not merely its support or its Shannon entropy. -/
theorem uniform_bijection_invariant {T : Type} [Fintype T] [DecidableEq T]
    (f : T → T) (hf : Function.Bijective f) :
    sliceMass f (uniform T)=uniform T := by
  classical
  let e := Equiv.ofBijective f hf
  funext y
  unfold sliceMass
  have h := Equiv.sum_comp e.symm (fun x : T => if f x=y then uniform T x else 0)
  rw [←h]
  change (∑ i, if e (e.symm i)=y then uniform T (e.symm i) else 0)=uniform T y
  simp [uniform]

section Period
variable {J K : Type} [Fintype J] [Field K]
variable (n : ℕ)
abbrev Reg := Fin n → K
abbrev Tuple := Reg (K:=K) n × Reg (K:=K) n × Reg (K:=K) n × (J→Reg (K:=K) n)

def packCancel (s : CancelState J (Reg (K:=K) n)) : Tuple (J:=J) (K:=K) n :=
  (s.c,s.a,s.b,s.x)

def unpackCancel (s : Tuple (J:=J) (K:=K) n) : CancelState J (Reg (K:=K) n) :=
  ⟨s.1,s.2.1,s.2.2.1,s.2.2.2⟩

def cancelTupleEquiv : CancelState J (Reg (K:=K) n) ≃ Tuple (J:=J) (K:=K) n where
  toFun := packCancel n
  invFun := unpackCancel n
  left_inv := by intro s; cases s; rfl
  right_inv := by intro s; rfl

/-- The actual nilpotent part of the recurrent cancellation map, in
the canonical product vector space of its microscopic registers. -/
def cancelLinearN : Module.End K (Tuple (J:=J) (K:=K) n) where
  toFun s := (s.2.1+s.2.2.1,∑ j,s.2.2.2 j,-∑ j,s.2.2.2 j,fun _=>s.1)
  map_add' := by
    intro x y
    apply Prod.ext
    · simp <;> abel
    · apply Prod.ext
      · simp [Finset.sum_add_distrib]
      · apply Prod.ext
        · simp [Finset.sum_add_distrib,neg_add] <;> abel
        · rfl
  map_smul' := by
    intro a x
    apply Prod.ext
    · simp [smul_add]
    · apply Prod.ext
      · simp [Finset.smul_sum]
      · apply Prod.ext
        · simp [Finset.smul_sum,smul_neg]
        · rfl

theorem cancel_linear_n_eval (s : CancelState J (Reg (K:=K) n)) :
    cancelLinearN n (packCancel n s)=packCancel n (cancelN s) := rfl

theorem cancel_linear_step_eval (s : CancelState J (Reg (K:=K) n)) :
    (1+cancelLinearN n : Module.End K (Tuple (J:=J) (K:=K) n)) (packCancel n s)=
      packCancel n (cancelStep s) := by
  apply Prod.ext
  · simp [packCancel,cancelStep,cancelLinearN,add_assoc]
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · simp [packCancel,cancelStep,cancelLinearN,sub_eq_add_neg]
      · rfl

theorem cancel_linear_nilpotent :
    (cancelLinearN n : Module.End K (Tuple (J:=J) (K:=K) n))^4=0 := by
  apply LinearMap.ext
  intro x
  let s := unpackCancel n x
  have hx : packCancel n s=x := rfl
  -- Extensionality on the tuple is not required; the four-fold
  -- composition is precisely the already established nilpotent map.
  rw [←hx]
  change cancelLinearN n (cancelLinearN n (cancelLinearN n (cancelLinearN n (packCancel n s)))) = 0
  simp only [cancel_linear_n_eval,cancelN_four]
  rfl

theorem cancel_iter_linear (s : CancelState J (Reg (K:=K) n)) (t : ℕ) :
    packCancel n (iterStep cancelStep s t)=
      ((1+cancelLinearN n : Module.End K (Tuple (J:=J) (K:=K) n))^t) (packCancel n s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterStep,←cancel_linear_step_eval,ih,pow_succ',Module.End.mul_apply]

/-- Exact exponent in the printed theorem: the least characteristic
power which is at least four is a period, including characteristic
two, three, and fields in which the branch count is zero. -/
theorem cancellation_characteristic_period_52 (hn : 0<n) (ell : ℕ)
    [CharP K ell] [Fact ell.Prime] (s : CancelState J (Reg (K:=K) n)) :
    iterStep cancelStep s (ell^Nat.clog ell 4)=s := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let T := Tuple (J:=J) (K:=K) n
  letI : Nontrivial T := inferInstanceAs (Nontrivial (Tuple (J:=J) (K:=K) n))
  letI : CharP (Module.End K T) ell :=
    charP_of_injective_algebraMap (algebraMap K (Module.End K T)).injective ell
  let N : Module.End K T := cancelLinearN n
  have hn4 : N^4=0 := cancel_linear_nilpotent n
  have hge : 4≤ell^Nat.clog ell 4 := Nat.le_pow_clog (Fact.out : ell.Prime).one_lt 4
  have hn0 : N^(ell^Nat.clog ell 4)=0 := by
    rw [←Nat.sub_add_cancel hge,pow_add,hn4,mul_zero]
  have hpow : (1+N)^(ell^Nat.clog ell 4)=1 := by
    rw [add_pow_char_pow_of_commute ell (Nat.clog ell 4) (Commute.one_left N),one_pow,hn0,add_zero]
  apply (cancelTupleEquiv (J:=J) (K:=K) n).injective
  change packCancel n (iterStep cancelStep s (ell^Nat.clog ell 4))=packCancel n s
  rw [cancel_iter_linear]
  change ((1+N)^(ell^Nat.clog ell 4)) (packCancel n s)=_
  rw [hpow]
  rfl

end Period
end
end Nightfall.GSP.Examples
