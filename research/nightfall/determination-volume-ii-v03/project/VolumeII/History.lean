import VolumeII.Dynamics
/-! Path laws and the history carried by a live trajectory. Each path ending
in a given state is represented exactly once. The last state comes first. -/
noncomputable section
namespace VolumeII.History
open Finset
variable {X : Type} [Fintype X]

def Hist (X : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => X × Hist X n

instance histories (n : ℕ) : Fintype (Hist X n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    let _ := ih
    exact inferInstanceAs (Fintype (X × Hist X n))

variable (p : X → ℝ) (K : ℕ → X → X → ℝ) (P : X → Bool)
def weight : (n : ℕ) → X → Hist X n → ℝ
  | 0,y,_ => p y
  | n+1,y,h => K n h.1 y * weight n h.1 h.2

def alive : (n : ℕ) → X → Hist X n → Bool
  | 0,y,_ => P y
  | n+1,y,h => P y && alive n h.1 h.2

def live : ℕ → X → ℝ
  | 0,y => if P y then p y else 0
  | n+1,y => if P y then ∑ x, K n x y * live n x else 0

theorem survivor (n : ℕ) (y : X) :
    live p K P n y = ∑ h, if alive P n y h then weight p K n y h else 0 := by
  induction n generalizing y with
  | zero =>
    change _ = ∑ _ : Unit, if P y then p y else 0
    simp [live]
  | succ n ih =>
    change _ = ∑ h : X × Hist X n, if P y && alive P n h.1 h.2 then
      K n h.1 y * weight p K n h.1 h.2 else 0
    rw [Fintype.sum_prod_type,live]
    cases e : P y <;> simp [ih,mul_sum]

theorem conservation (a : ∑ x, p x = 1) (k : ∀ i x, ∑ y, K i x y = 1) (n : ℕ) :
    ∑ y, ∑ h, weight p K n y h = 1 := by
  induction n with
  | zero =>
    change (∑ y, ∑ _ : Unit, p y) = 1
    simpa
  | succ n ih =>
    change (∑ y, ∑ h : X × Hist X n, K n h.1 y * weight p K n h.1 h.2) = 1
    rw [sum_comm,Fintype.sum_prod_type]
    simp_rw [←sum_mul,k,one_mul]
    exact ih

theorem exit_mass (a : ∑ x, p x = 1) (k : ∀ i x, ∑ y, K i x y = 1) (n : ℕ) :
    (∑ y, ∑ h, if alive P n y h then 0 else weight p K n y h) =
      1 - ∑ y, live p K P n y := by
  rw [←conservation p K a k n,←sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  rw [survivor,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem first_le_count {H : Type} [Fintype H] (prob : H → ℝ) (n : H → ℕ)
    (pos : ∀ h, 0 ≤ prob h) :
    (∑ h, if 0 < n h then prob h else 0) ≤ ∑ h, prob h * n h := by
  apply sum_le_sum
  intro h _
  split
  next hit => exact le_mul_of_one_le_right (pos h) (by exact_mod_cast hit)
  next => exact mul_nonneg (pos h) (Nat.cast_nonneg _)

theorem normalizers {H : Type} [Fintype H] (a z : H → List ℝ)
    (len : ∀ h, (a h).length = (z h).length) :
    (∑ h, (List.zipWith (· * ·) (a h) (z h)).prod) = ∑ h, (a h).prod * (z h).prod :=
  sum_congr rfl fun h _ => Dynamics.product_mass _ _ (len h)

theorem bounded_partition {H : Type} [Fintype H] (a f : H → ℝ) (B C : ℝ)
    (bound : ∑ h, |a h| ≤ B) (pos : 0 ≤ C) (norm : ∀ h, |f h| ≤ C) :
    |∑ h, a h * f h| ≤ B*C := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right bound pos)
  rw [sum_mul]
  apply sum_le_sum
  intro h _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm h) (abs_nonneg _)
end VolumeII.History
