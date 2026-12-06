import GSPProductKernel
import GSPActivationBounds

namespace Nightfall.GSP.Noisy

open Nightfall.GEv6 Nightfall.GSP.Information
open scoped BigOperators

section TV
variable {T : Type} [Fintype T]

noncomputable def tv (p q : T → ℝ) : ℝ :=
  (∑ t,|p t-q t|)/2

noncomputable def eventMass (p : T → ℝ) (E : T → Prop) : ℝ := by
  classical
  exact ∑ t,if E t then p t else 0

theorem eventMass_indicator (p : T → ℝ) (E : T → Prop) [DecidablePred E] :
    eventMass p E = ∑ t,p t*(if E t then 1 else 0) := by
  unfold eventMass
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : E t <;> simp [h]

theorem tv_triangle (p q r : T → ℝ) : tv p r≤tv p q+tv q r := by
  unfold tv
  have h : (∑ t,|p t-r t|)≤∑ t,(|p t-q t|+|q t-r t|) := by
    apply Finset.sum_le_sum
    intro t ht
    have he : p t-r t=(p t-q t)+(q t-r t) := by ring
    rw [he]
    exact abs_add_le _ _
  rw [Finset.sum_add_distrib] at h
  linarith

theorem tv_event (p q : T → ℝ) (E : T → Prop)
    (ht : ∑ t,p t=∑ t,q t) :
    |eventMass p E-eventMass q E|≤tv p q := by
  classical
  let a := ∑ t,if E t then p t-q t else 0
  let b := ∑ t,if E t then 0 else p t-q t
  have hab : a+b=0 := by
    unfold a b
    rw [←Finset.sum_add_distrib]
    have he : (∑ t, ((if E t then p t-q t else 0)+(if E t then 0 else p t-q t))) =
        (∑ t,(p t-q t)) := by
      apply Finset.sum_congr rfl
      intro t ht
      split_ifs <;> ring
    rw [he,Finset.sum_sub_distrib,ht,sub_self]
  have ha : eventMass p E-eventMass q E=a := by
    unfold eventMass a
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    split_ifs <;> ring
  have ha' : |a|≤∑ t,if E t then |p t-q t| else 0 := by
    unfold a
    simpa only [apply_ite abs,abs_zero] using
      (Finset.abs_sum_le_sum_abs (fun t : T => if E t then p t-q t else 0) Finset.univ)
  have hb' : |b|≤∑ t,if E t then 0 else |p t-q t| := by
    unfold b
    simpa only [apply_ite abs,abs_zero] using
      (Finset.abs_sum_le_sum_abs (fun t : T => if E t then 0 else p t-q t) Finset.univ)
  have he : b=-a := by linarith
  rw [he,abs_neg] at hb'
  have hsum : (∑ t,if E t then |p t-q t| else 0)+
      (∑ t,if E t then 0 else |p t-q t|)=∑ t,|p t-q t| := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    split_ifs <;> ring
  rw [ha]
  unfold tv
  linarith

theorem tv_symm (p q : T → ℝ) : tv p q=tv q p := by
  unfold tv
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  exact abs_sub_comm _ _

end TV

abbrev F := ZMod 2

inductive Node (J : Type)
  | c
  | a
  | b
  | x (j : J)
  deriving DecidableEq, Fintype

variable {J : Type} [Fintype J] [DecidableEq J]

abbrev Flat (J : Type) (n : ℕ) := Node J × Fin n → F

def localRegister {n : ℕ} (s : Flat J n) (i : Node J) : Fin n → F :=
  fun b => s (i,b)

def cancel {n : ℕ} (s : Flat J n) : Flat J n
  | (.c,k) => s (.c,k)+s (.a,k)+s (.b,k)
  | (.a,k) => s (.a,k)+∑ j,s (.x j,k)
  | (.b,k) => s (.b,k)-∑ j,s (.x j,k)
  | (.x j,k) => s (.x j,k)+s (.c,k)

def bitMass (η : ℝ) (b y : F) : ℝ :=
  if y=b then 1-η else η

theorem bitMass_total (η : ℝ) (b : F) :
    ∑ y,bitMass η b y=1 := by
  have h : (Finset.univ : Finset F) = {0,1} := by decide
  rw [h]
  rcases Nightfall.GSP.Activation.bit_zero_or_one b with hb|hb <;>
    rw [hb] <;> simp [bitMass,Finset.sum_insert] <;> ring

def noisyLaw {n : ℕ} (η : ℝ) (s : Flat J n) : Flat J n → ℝ :=
  prodMass (fun t => bitMass η (cancel s t))

theorem noisyLaw_total {n : ℕ} (η : ℝ) (s : Flat J n) :
    ∑ y,noisyLaw η s y=1 := by
  unfold noisyLaw
  rw [prodMass_sum]
  simp [bitMass_total]

theorem noisyLaw_nonneg {n : ℕ} (η : ℝ) (hη : 0≤η) (hη' : η≤1)
    (s y : Flat J n) : 0≤noisyLaw η s y := by
  unfold noisyLaw prodMass
  apply Finset.prod_nonneg
  intro t ht
  change 0 ≤ (if y t = cancel s t then 1-η else η)
  split_ifs <;> linarith

/-- Exact marginal of the independent output-bit noise. No assumption
that the encoder exposes or can read the unencoded noisy bit is used. -/
theorem noisy_bit_marginal {n : ℕ} (η : ℝ) (s : Flat J n)
    (t : Node J×Fin n) (b : F) :
    eventMass (noisyLaw η s) (fun y => y t=b)=bitMass η (cancel s t) b := by
  classical
  let p : (Node J×Fin n) → F → ℝ := fun u a =>
    if u=t then (if a=b then bitMass η (cancel s u) a else 0)
    else bitMass η (cancel s u) a
  have hterm (y : Flat J n) :
      (if y t=b then noisyLaw η s y else 0)=prodMass p y := by
    by_cases h : y t=b
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro u hu
      by_cases he : u=t
      · subst u; simp [p,h]
      · simp [p,he]
    · rw [if_neg h]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [p,h])
  calc
    eventMass (noisyLaw η s) (fun y => y t=b) = ∑ y,prodMass p y := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro y hy
      by_cases h : y t=b <;> simpa [h] using hterm y
    _ = _ := by
      rw [prodMass_sum,←Finset.mul_prod_erase Finset.univ (fun u => ∑ a,p u a)
        (Finset.mem_univ t)]
      have hrest : (∏ u∈Finset.univ.erase t,∑ a,p u a)=1 := by
        apply Finset.prod_eq_one
        intro u hu
        simp [p,(Finset.mem_erase.mp hu).1,bitMass_total]
      rw [hrest,mul_one]
      simp [p]

variable {n : ℕ} {Z : Node J → Type}
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]

def encode (e : (i : Node J) → (Fin n→F) → Z i) (s : Flat J n) : Plant Z :=
  fun i => e i (localRegister s i)

def FiberBit (e : (i : Node J) → (Fin n→F) → Z i)
    (i : Node J) (k : Fin n) : Prop :=
  ∀ x y,e i x=e i y → x k=y k

/-- The decoder is a genuine function on labels; unreachable labels
are assigned zero. It is obtained solely from fiber constancy. -/
noncomputable def decodeBit (e : (i : Node J) → (Fin n→F) → Z i)
    (i : Node J) (k : Fin n) (z : Z i) : F :=
  if h : ∃ x,e i x=z then (Classical.choose h) k else 0

theorem decodeBit_correct (e : (i : Node J) → (Fin n→F) → Z i)
    (i : Node J) (k : Fin n) (h : FiberBit e i k) (x : Fin n→F) :
    decodeBit e i k (e i x)=x k := by
  have he : ∃ y,e i y=e i x := ⟨x,rfl⟩
  simp only [decodeBit,dif_pos he]
  exact h _ _ (Classical.choose_spec he)

theorem encoded_event_bit (e : (i : Node J) → (Fin n→F) → Z i)
    (i : Node J) (k : Fin n) (h : FiberBit e i k)
    (η : ℝ) (s : Flat J n) :
    eventMass (sliceMass (encode e) (noisyLaw η s))
      (fun z => decodeBit e i k (z i)=1)=bitMass η (cancel s (i,k)) 1 := by
  classical
  have he : eventMass (sliceMass (encode e) (noisyLaw η s))
      (fun z => decodeBit e i k (z i)=1)=
      eventMass (noisyLaw η s) (fun y => y (i,k)=1) := by
    rw [eventMass_indicator,eventMass_indicator,ProductKernel.push_expectation]
    apply Finset.sum_congr rfl
    intro y hy
    have hd : decodeBit e i k ((encode e y) i)=y (i,k) :=
      decodeBit_correct e i k h (localRegister y i)
    by_cases hb : y (i,k)=1 <;> simp [hd,hb]
  rw [he,noisy_bit_marginal]

/-- Approximation in next encoded-state law is the premise of
Proposition 6.3, including arbitrary centralized replacement kernels. -/
def ApproximateClosure (e : (i : Node J) → (Fin n→F) → Z i)
    (η ε : ℝ) (Q : Plant Z → Plant Z → ℝ) : Prop :=
  (∀ z,∑ z',Q z z'=1) ∧
  (∀ s,tv (sliceMass (encode e) (noisyLaw η s)) (Q (encode e s))≤ε)

theorem noiseless_bit_forced
    (e : (i : Node J) → (Fin n→F) → Z i)
    (η ε : ℝ) (Q : Plant Z → Plant Z → ℝ)
    (hη : 0≤η) (hη' : η<1/2) (hε : ε<(1-2*η)/2)
    (hQ : ApproximateClosure e η ε Q)
    (i : Node J) (k : Fin n) (hbit : FiberBit e i k)
    (s t : Flat J n) (hs : encode e s=encode e t) :
    cancel s (i,k)=cancel t (i,k) := by
  let p := sliceMass (encode e) (noisyLaw η s)
  let q := sliceMass (encode e) (noisyLaw η t)
  let r := Q (encode e s)
  have hpq : tv p q≤2*ε := by
    have h1 := hQ.2 s
    have h2 := hQ.2 t
    rw [←hs] at h2
    have h3 := tv_triangle p r q
    rw [tv_symm r q] at h3
    linarith
  have htot : ∑ z,p z=∑ z,q z := by
    change (∑ z,sliceMass (encode e) (noisyLaw η s) z)=
      ∑ z,sliceMass (encode e) (noisyLaw η t) z
    rw [slice_mass_total,slice_mass_total,noisyLaw_total,noisyLaw_total]
  have he := (tv_event p q (fun z => decodeBit e i k (z i)=1) htot).trans hpq
  change |eventMass (sliceMass (encode e) (noisyLaw η s)) _-
    eventMass (sliceMass (encode e) (noisyLaw η t)) _|≤2*ε at he
  rw [encoded_event_bit e i k hbit,encoded_event_bit e i k hbit] at he
  by_contra hne
  have hz : |bitMass η (cancel s (i,k)) 1-bitMass η (cancel t (i,k)) 1|=1-2*η := by
    rcases Nightfall.GSP.Activation.bit_zero_or_one (cancel s (i,k)) with h0|h1
    · rcases Nightfall.GSP.Activation.bit_zero_or_one (cancel t (i,k)) with ht0|ht1
      · exact (hne (h0.trans ht0.symm)).elim
      · rw [h0,ht1]
        norm_num [bitMass]
        rw [abs_of_nonpos (by linarith)]
        ring
    · rcases Nightfall.GSP.Activation.bit_zero_or_one (cancel t (i,k)) with ht0|ht1
      · rw [h1,ht0]
        norm_num [bitMass]
        rw [abs_of_nonneg (by linarith)]
        ring
      · exact (hne (h1.trans ht1.symm)).elim
  rw [hz] at he
  linarith

def single (i : Node J) (x : Fin n→F) : Flat J n :=
  fun t => if t.1=i then x t.2 else 0

theorem same_encoded_single (e : (i : Node J) → (Fin n→F) → Z i)
    (i : Node J) (u v : Fin n→F) (h : e i u=e i v) :
    encode e (single i u)=encode e (single i v) := by
  funext j
  by_cases hj : j=i
  · subst j
    have hu : localRegister (single i u) i=u := by
      funext k; change (if i=i then u k else 0)=u k; simp
    have hv : localRegister (single i v) i=v := by
      funext k; change (if i=i then v k else 0)=v k; simp
    simpa only [encode,hu,hv] using h
  · apply congrArg (e j)
    funext k
    change (if j=i then u k else 0)=(if j=i then v k else 0)
    simp [hj]

/-- The complete robust injectivity implication on the actual
cancellation family. Every localRegister alphabet retains every bit when the
one-step total variation threshold is strict. -/
theorem robust_cancellation_injective
    (e : (i : Node J) → (Fin n→F) → Z i)
    (η ε : ℝ) (Q : Plant Z → Plant Z → ℝ)
    (hη : 0≤η) (hη' : η<1/2) (hε : ε<(1-2*η)/2)
    (hQ : ApproximateClosure e η ε Q)
    (hrec : Function.Injective (e .c)) :
    ∀ i,Function.Injective (e i) := by
  have hc : ∀ k,FiberBit e .c k := by
    intro k u v h
    rw [hrec h]
  have ha : Function.Injective (e .a) := by
    intro u v h
    funext k
    have he := noiseless_bit_forced e η ε Q hη hη' hε hQ .c k (hc k)
      (single .a u) (single .a v) (same_encoded_single e .a u v h)
    simpa [cancel,single] using he
  have hb : Function.Injective (e .b) := by
    intro u v h
    funext k
    have he := noiseless_bit_forced e η ε Q hη hη' hε hQ .c k (hc k)
      (single .b u) (single .b v) (same_encoded_single e .b u v h)
    simpa [cancel,single] using he
  intro i
  cases i with
  | c => exact hrec
  | a => exact ha
  | b => exact hb
  | x j =>
    intro u v h
    funext k
    have hbit : FiberBit e .a k := by intro x y h'; rw [ha h']
    have he := noiseless_bit_forced e η ε Q hη hη' hε hQ .a k hbit
      (single (.x j) u) (single (.x j) v) (same_encoded_single e (.x j) u v h)
    simpa [cancel,single] using he

end Nightfall.GSP.Noisy
