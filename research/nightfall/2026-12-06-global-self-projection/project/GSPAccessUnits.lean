import GSPControlledAccess
import GSPNoisy

namespace Nightfall.GSP.Fano
open scoped BigOperators
open Nightfall.GSP.Noisy

/-- TV of the entire transcript controls the actual designated output event. -/
theorem transcript_tv_output_error {T A : Type} [Fintype T]
    (p q : T → ℝ) (read : T → A) (a : A) (ε : ℝ)
    (hp : ∑ t,p t=1) (hq : ∑ t,q t=1)
    (hexact : eventMass p (fun t=>read t=a)=1)
    (h : tv p q≤ε) :
    1-eventMass q (fun t=>read t=a)≤ε := by
  have he := tv_event p q (fun t=>read t=a) (hp.trans hq.symm)
  rw [hexact] at he
  exact (le_abs_self _).trans (he.trans h)

/-- Input-dependent transcript laws with a uniform TV guarantee give an
average symbol error guarantee for any normalized input prior. -/
theorem average_transcript_tv_output_error {X T A : Type} [Fintype X] [Fintype T]
    (w : X→ℝ) (hw : ∀ x,0≤w x) (hw1 : ∑ x,w x=1)
    (p q : X→T→ℝ) (read : T→A) (a : X→A) (ε : ℝ)
    (hp : ∀ x,∑ t,p x t=1) (hq : ∀ x,∑ t,q x t=1)
    (hexact : ∀ x,eventMass (p x) (fun t=>read t=a x)=1)
    (h : ∀ x,tv (p x) (q x)≤ε) :
    (∑ x,w x*(1-eventMass (q x) (fun t=>read t=a x)))≤ε := by
  calc
    _ ≤ ∑ x,w x*ε := Finset.sum_le_sum (fun x _ =>
      mul_le_mul_of_nonneg_left
        (transcript_tv_output_error (p x) (q x) read (a x) ε
          (hp x) (hq x) (hexact x) (h x)) (hw x))
    _ = ε := by rw [←Finset.sum_mul,hw1,one_mul]

/-- The paper uses bits, while the entropy library uses nats. -/
theorem random_access_in_bits (q r L : ℕ) (ε : ℝ)
    (h : (r:ℝ)*(Real.log q-fanoTerm q ε)≤Real.log L) :
    (r:ℝ)*(Real.log q/Real.log 2-binaryEntropy ε/Real.log 2-
      ε*(Real.log (q-1:ℕ)/Real.log 2))≤Real.log L/Real.log 2 := by
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ h2).2
  have he : (r:ℝ)*(Real.log q/Real.log 2-binaryEntropy ε/Real.log 2-
      ε*(Real.log (q-1:ℕ)/Real.log 2))*Real.log 2 =
      (r:ℝ)*(Real.log q-fanoTerm q ε) := by
    unfold fanoTerm
    field_simp [h2.ne']
    <;> ring
  rw [he]
  exact h

theorem fano_at_zero (q : ℕ) : fanoTerm q 0=0 := by
  simp [fanoTerm,binaryEntropy,Real.negMulLog]

/-- The zero-error logarithmic lower bound is exactly the alphabet bound. -/
theorem zero_error_cardinality (q r L : ℕ) (hq : 0<q) (hL : 0<L)
    (h : (r:ℝ)*(Real.log q-fanoTerm q 0)≤Real.log L) :
    q^r≤L := by
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hL' : 0<(L:ℝ) := by exact_mod_cast hL
  rw [fano_at_zero,sub_zero,←Real.log_pow] at h
  exact_mod_cast (Real.log_le_log_iff (pow_pos hq' r) hL').mp h

end Nightfall.GSP.Fano
