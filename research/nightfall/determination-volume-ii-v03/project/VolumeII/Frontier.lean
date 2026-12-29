import VolumeII.Purchases
import VolumeII.Base

/-! Volume II, p. 17. Installation prices may be arbitrary nonnegative
real numbers. The rational breakpoints coincide with frontier.csv. -/
namespace VolumeII.Frontier
open VolumeII.Supply VolumeII.ExactRisk VolumeII.Cases
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def representative : ℕ → Fin 64
  | 0 => 0
  | 1 => 2
  | 2 => 18
  | 3 => 26
  | 4 => 30
  | 5 => 31
  | _ => 63

def base (i : ℕ) : ℚ := operatingCosts[(representative i).val]!

def lower : ℕ → ℚ
  | 0 => 196902971/1009120896
  | 1 => 14418199/51485760
  | 2 => 170161227432068317/994067372108601252
  | 3 => 13405558828442175397145743/526541090671259826978816000
  | _ => 0

def upper : ℕ → ℚ
  | 1 => 27/245
  | 2 => lower 0
  | 3 => lower 2
  | 4 => lower 3
  | _ => 0

noncomputable def line (p : ℝ) (i : ℕ) : ℝ := (base i : ℝ) + i*p
noncomputable def total (p : ℝ) (m : Fin 64) : ℝ :=
  (solveOn computed m.val : ℝ) + pop m.val * p

def optimal (p : ℝ) (k : Fin 7) :=
  ∃ m : Fin 64, pop m.val = k.val ∧ ∀ n : Fin 64, total p m ≤ total p n

theorem lookup (m : Fin 64) :
    solveOn computed m.val = operatingCosts[m.val]! := by
  rw [← all_installations]
  simp [masks,getElem!_pos,m.isLt]

theorem minima :
    (∀ m : Fin 64, pop m.val < 7 ∧ base (pop m.val) ≤ operatingCosts[m.val]!) ∧
    (∀ k : Fin 7, pop (representative k.val).val = k.val) := by decide +kernel

theorem by_size (p : ℝ) (k : Fin 7) :
    optimal p k ↔ ∀ j : Fin 7, line p k.val ≤ line p j.val := by
  have lb (m : Fin 64) : line p (pop m.val) ≤ total p m := by
    rw [line,total,lookup]
    have a : (base (pop m.val) : ℝ) ≤ (operatingCosts[m.val]! : ℝ) := by
      exact_mod_cast (minima.1 m).2
    exact add_le_add_left a _
  have hit (j : Fin 7) : total p (representative j.val) = line p j.val := by
    rw [total,lookup,minima.2 j]
    rfl
  constructor
  · rintro ⟨m,size,h⟩ j
    have a := (lb m).trans (h (representative j.val))
    rwa [size,hit j] at a
  · intro h
    refine ⟨representative k.val,minima.2 k,fun m => ?_⟩
    rw [hit]
    exact (h ⟨pop m.val,(minima.1 m).1⟩).trans (lb m)

/-- Every pairwise slope is bounded on both sides. Every positive lower
endpoint and every finite upper endpoint has an attaining rival. -/
theorem slopes :
    (∀ i j : Fin 7, i.val < j.val →
      base i.val - base j.val ≤ ((j.val : ℚ) - i.val) * lower i.val ∧
      ((j.val : ℚ) - i.val) * upper j.val ≤ base i.val - base j.val) ∧
    (∀ i : Fin 7, lower i.val = 0 ∨ ∃ j : Fin 7, i.val < j.val ∧
      base i.val - base j.val = ((j.val : ℚ) - i.val) * lower i.val) ∧
    (∀ j : Fin 7, 0 < j.val → ∃ i : Fin 7, i.val < j.val ∧
      base i.val - base j.val = ((j.val : ℚ) - i.val) * upper j.val) := by
  decide +kernel

theorem crossing (p : ℝ) (i j : ℕ) :
    (line p i ≤ line p j ↔ (base i : ℝ) - base j ≤ ((j : ℝ) - i)*p) ∧
    (line p j ≤ line p i ↔ ((j : ℝ) - i)*p ≤ (base i : ℝ) - base j) := by
  unfold line
  rw [sub_mul]
  constructor <;> constructor <;> intro h <;> linarith

theorem regions (p : ℝ) (hp : 0 ≤ p) (k : Fin 7) :
    optimal p k ↔ (lower k.val : ℝ) ≤ p ∧ (0 < k.val → p ≤ (upper k.val : ℝ)) := by
  rw [by_size]
  have pos (i j : Fin 7) (lt : i.val < j.val) : 0 < (j.val : ℝ) - i.val :=
    sub_pos.mpr (by exact_mod_cast lt)
  constructor
  · intro h
    constructor
    · rcases slopes.2.1 k with z|⟨j,lt,e⟩
      · simpa [z] using hp
      have a : (base k.val : ℝ) - base j.val =
          ((j.val : ℝ) - k.val) * (lower k.val : ℝ) := by exact_mod_cast e
      apply le_of_mul_le_mul_left _ (pos k j lt)
      rw [← a]
      exact (crossing ..).1.mp (h j)
    · intro hk
      obtain ⟨i,lt,e⟩ := slopes.2.2 k hk
      have a : (base i.val : ℝ) - base k.val =
          ((k.val : ℝ) - i.val) * (upper k.val : ℝ) := by exact_mod_cast e
      apply le_of_mul_le_mul_left _ (pos i k lt)
      rw [← a]
      exact (crossing ..).2.mp (h i)
  · rintro ⟨lo,hi⟩ j
    rcases lt_trichotomy k.val j.val with lt|eq|lt
    · have a : (base k.val : ℝ) - base j.val ≤
          ((j.val : ℝ) - k.val) * (lower k.val : ℝ) := by exact_mod_cast (slopes.1 k j lt).1
      exact (crossing ..).1.mpr (a.trans (mul_le_mul_of_nonneg_left lo (pos k j lt).le))
    · rw [eq]
    · have a : ((k.val : ℝ) - j.val) * (upper k.val : ℝ) ≤
          (base j.val : ℝ) - base k.val := by exact_mod_cast (slopes.1 j k lt).2
      exact (crossing ..).2.mpr ((mul_le_mul_of_nonneg_left (hi (by omega))
        (pos j k lt).le).trans a)

theorem one_never (p : ℝ) (hp : 0 ≤ p) : ¬ optimal p 1 := by
  intro h
  obtain ⟨lo,hi⟩ := (regions p hp 1).mp h
  have e : upper (1 : Fin 7).val < lower (1 : Fin 7).val := by decide +kernel
  have a : (upper (1 : Fin 7).val : ℝ) < (lower (1 : Fin 7).val : ℝ) := by exact_mod_cast e
  exact (not_lt.mpr (lo.trans (hi (by decide)))) a

end VolumeII.Frontier
