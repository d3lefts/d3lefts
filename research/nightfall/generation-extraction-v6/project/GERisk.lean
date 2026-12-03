import Mathlib

/-! Section 12.1. Unnormalized finite masses make zero-probability branches
harmless; the root mass is one. The policy has actual coordinate observations
and real leaf estimates, not an abstract optimal-value oracle. -/
namespace Nightfall.GEv6
open Finset
section Risk
variable {X : Type*} [Fintype X]

noncomputable def mass (p : X → ℝ) : ℝ := ∑ x, p x
noncomputable def mean (p f : X → ℝ) : ℝ := (∑ x, p x * f x) / mass p
noncomputable def loss (p f : X → ℝ) (a : ℝ) : ℝ :=
  ∑ x, p x * (f x - a)^2

theorem loss_decomposition (p f : X → ℝ) (a m : ℝ)
    (hc : ∑ x, p x * (f x - m) = 0) :
    loss p f a = loss p f m + mass p * (m-a)^2 := by
  unfold loss mass
  have he : (∑ x, p x * (f x - a)^2) =
      ∑ x, (p x * (f x - m)^2 +
        (2*(m-a))*(p x*(f x-m)) + p x*(m-a)^2) := by
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hc, mul_zero, add_zero, ← Finset.sum_mul]

theorem posterior_centered (p f : X → ℝ) (hm : mass p ≠ 0) :
    ∑ x, p x * (f x - mean p f) = 0 := by
  unfold mean
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (∑ x, p x * f x) - mass p * ((∑ x, p x * f x) / mass p) = 0
  field_simp <;> ring

theorem posterior_mean_optimal (p f : X → ℝ) (a : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hm : mass p ≠ 0) :
    loss p f (mean p f) ≤ loss p f a := by
  rw [loss_decomposition p f a (mean p f) (posterior_centered p f hm)]
  have h : 0 ≤ mass p := Finset.sum_nonneg (fun x _ => hp x)
  exact le_add_of_nonneg_right (mul_nonneg h (sq_nonneg _))

/-- Conditional Bernoulli Pearson divergence: both outcomes included. -/
theorem bernoulli_pearson (m u : ℝ) (h0 : 0 < u) (h1 : u < 1) :
    (m-u)^2/u + ((1-m)-(1-u))^2/(1-u) =
      (m-u)^2/(u*(1-u)) := by
  have hn : 1-u ≠ 0 := by linarith
  field_simp [h0.ne', hn]
  <;> ring

theorem pearson_weighted {Y : Type*} [Fintype Y]
    (p m : Y → ℝ) (u : ℝ) (h0 : 0 < u) (h1 : u < 1) :
    u*(1-u) * (∑ y, p y *
      ((m y-u)^2/u + ((1-m y)-(1-u))^2/(1-u))) =
      ∑ y, p y * (m y-u)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [bernoulli_pearson (m y) u h0 h1]
  have hn : u*(1-u) ≠ 0 := mul_ne_zero h0.ne' (by linarith)
  field_simp [hn]

end Risk

inductive ReadTree (I A : Type) where
  | stop : ℝ → ReadTree I A
  | read : I → (A → ReadTree I A) → ReadTree I A

def Fits {I A : Type} : Nat → ReadTree I A → Prop
  | _, .stop _ => True
  | 0, .read _ _ => False
  | n+1, .read _ next => ∀ a, Fits n (next a)

def restrictMass {X : Type*} {I A : Type} [DecidableEq A]
    (obs : I → X → A) (p : X → ℝ) (i : I) (a : A) : X → ℝ :=
  fun x => if obs i x = a then p x else 0

noncomputable def treeLoss {X : Type*} {I A : Type} [Fintype X] [Fintype A] [DecidableEq A]
    (obs : I → X → A) (f : X → ℝ) (p : X → ℝ) : ReadTree I A → ℝ
  | .stop a => loss p f a
  | .read i next => ∑ a, treeLoss obs f (restrictMass obs p i a) (next a)

/-- A certificate on unnormalized beliefs and remaining depth. This variant
allows repeated queries (they provide no new information); it checks every read. -/
def RiskCertificate {X : Type*} {I A : Type} [Fintype X] [Fintype A] [DecidableEq A]
    (obs : I → X → A) (f : X → ℝ) (L : (X → ℝ) → Nat → ℝ) : Prop :=
  (∀ p n a, L p n ≤ loss p f a) ∧
  (∀ p n i, L p (n+1) ≤ ∑ a, L (restrictMass obs p i a) n)

theorem risk_certificate_sound {X : Type*} {I A : Type} [Fintype X] [Fintype A] [DecidableEq A]
    (obs : I → X → A) (f : X → ℝ) (L : (X → ℝ) → Nat → ℝ)
    (hL : RiskCertificate obs f L) :
    ∀ (n : Nat) (p : X → ℝ) (t : ReadTree I A), Fits n t →
      L p n ≤ treeLoss obs f p t := by
  intro n
  induction n with
  | zero =>
    intro p t ht
    cases t with
    | stop a => exact hL.1 p 0 a
    | read i next => exact False.elim ht
  | succ n ih =>
    intro p t ht
    cases t with
    | stop a => exact hL.1 p (n+1) a
    | read i next =>
      change (∀ a, Fits n (next a)) at ht
      change L p (n+1) ≤ ∑ a, treeLoss obs f (restrictMass obs p i a) (next a)
      exact (hL.2 p n i).trans (Finset.sum_le_sum (fun a _ =>
        ih (restrictMass obs p i a) (next a) (ht a)))

theorem matching_risk_policy {X : Type*} {I A : Type} [Fintype X] [Fintype A] [DecidableEq A]
    (obs : I → X → A) (f : X → ℝ) (L : (X → ℝ) → Nat → ℝ)
    (hL : RiskCertificate obs f L) (n : Nat) (p : X → ℝ)
    (t : ReadTree I A) (ht : Fits n t) (he : treeLoss obs f p t = L p n) :
    ∀ u : ReadTree I A, Fits n u → treeLoss obs f p t ≤ treeLoss obs f p u := by
  intro u hu
  rw [he]
  exact risk_certificate_sound obs f L hL n p u hu

end Nightfall.GEv6
