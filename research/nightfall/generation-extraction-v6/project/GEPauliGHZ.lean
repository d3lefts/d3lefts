import Mathlib

/-! Proposition 6.4 on actual finite matrices: below full Pauli weight,
a coherent GHZ state has the same expectation as a one-fair-bit
mixture of the two computational-basis product states. -/
namespace Nightfall.GEv6.PauliGHZ
open Finset
open scoped BigOperators

inductive Pauli
  | identity | x | y | z
  deriving DecidableEq

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Config (I : Type*) := I → Bool

def constantConfig (a : Bool) : Config I := fun _ => a

noncomputable def single (p : Pauli) (a b : Bool) : ℂ :=
  match p with
  | .identity => if a = b then 1 else 0
  | .x => if a = b then 0 else 1
  | .y => if a = b then 0 else if a then Complex.I else -Complex.I
  | .z => if a = b then (if a then -1 else 1) else 0

noncomputable def pauliWord (p : I → Pauli) : Matrix (Config I) (Config I) ℂ :=
  fun a b => ∏ i, single (p i) (a i) (b i)

def weight (p : I → Pauli) : ℕ :=
  (Finset.univ.filter (fun i => p i ≠ .identity)).card

noncomputable def matrixUnit (u v : Config I) : Matrix (Config I) (Config I) ℂ :=
  fun a b => if a = u ∧ b = v then 1 else 0

noncomputable def branchState (z : Bool) : Matrix (Config I) (Config I) ℂ :=
  matrixUnit (constantConfig z) (constantConfig z)

noncomputable def fairBitMixture : Matrix (Config I) (Config I) ℂ :=
  fun a b => (branchState false a b + branchState true a b) / 2

noncomputable def ghzDensity : Matrix (Config I) (Config I) ℂ :=
  fun a b => (branchState false a b + branchState true a b +
    matrixUnit (constantConfig false) (constantConfig true) a b +
    matrixUnit (constantConfig true) (constantConfig false) a b) / 2

noncomputable def ghzAmplitude : ℂ := (Real.sqrt (1/2 : ℝ) : ℂ)

noncomputable def ghzKet (a : Config I) : ℂ :=
  if a = constantConfig false ∨ a = constantConfig true then
    ghzAmplitude else 0

theorem existence_identity (p : I → Pauli) (hw : weight p < Fintype.card I) :
    ∃ i, p i = .identity := by
  by_contra! hn
  have he : (Finset.univ.filter (fun i => p i ≠ .identity)) = Finset.univ := by
    ext i
    simp [hn i]
  rw [weight, he, Finset.card_univ] at hw
  exact (Nat.lt_irrefl _) hw

theorem branch_state_product (z : Bool) (a b : Config I) :
    branchState z a b = ∏ i, (if a i = z ∧ b i = z then (1 : ℂ) else 0) := by
  by_cases h : a = constantConfig z ∧ b = constantConfig z
  · rcases h with ⟨rfl,rfl⟩
    simp [branchState, matrixUnit, constantConfig]
  · have hi : ∃ i, ¬ (a i = z ∧ b i = z) := by
      by_contra! hall
      exact h ⟨funext (fun i => (hall i).1), funext (fun i => (hall i).2)⟩
    obtain ⟨i,hi⟩ := hi
    have hz : (∏ j, (if a j = z ∧ b j = z then (1 : ℂ) else 0)) = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    simp [branchState, matrixUnit, h, hz]

theorem ghz_density_eq_ket_outer (hne : (constantConfig false : Config I) ≠ constantConfig true)
    (a b : Config I) : ghzDensity a b = ghzKet a * star (ghzKet b) := by
  have hstar : star ghzAmplitude = ghzAmplitude := by simp [ghzAmplitude]
  have hs : ghzAmplitude * ghzAmplitude = (1/2 : ℂ) := by
    unfold ghzAmplitude
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
    norm_num
  by_cases ha0 : a = constantConfig false <;> by_cases ha1 : a = constantConfig true <;>
    by_cases hb0 : b = constantConfig false <;> by_cases hb1 : b = constantConfig true
  all_goals try solve | exact False.elim (hne (ha0.symm.trans ha1)) |
    exact False.elim (hne (hb0.symm.trans hb1))
  all_goals simp [ghzDensity, ghzKet, branchState, matrixUnit, ha0, ha1, hb0, hb1, hne, hne.symm, hstar, hs]

theorem ghz_word_offdiag (p : I → Pauli) (hw : weight p < Fintype.card I)
    (a b : Bool) (hab : a ≠ b) :
    pauliWord p (constantConfig a) (constantConfig b) = 0 := by
  obtain ⟨i,hi⟩ := existence_identity p hw
  unfold pauliWord
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [single, hi, constantConfig, hab]

/-- The trace expectation matches on every Pauli word below full weight,
simultaneously for one fixed ensemble of two product branches. -/
theorem manuscript_ghz_pauli_expectation (p : I → Pauli) (d : ℕ)
    (hd : d < Fintype.card I) (hp : weight p ≤ d) :
    Matrix.trace (ghzDensity * pauliWord p) =
      Matrix.trace (fairBitMixture * pauliWord p) := by
  have hw := lt_of_le_of_lt hp hd
  have hcancel (u v : Bool) (huv : u ≠ v) (a b : Config I) :
      matrixUnit (constantConfig u) (constantConfig v) a b * pauliWord p b a = 0 := by
    by_cases h : a = constantConfig u ∧ b = constantConfig v
    · rcases h with ⟨rfl,rfl⟩
      rw [ghz_word_offdiag p hw v u (Ne.symm huv), mul_zero]
    · simp [matrixUnit,h]
  simp only [Matrix.trace, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have h₀ := hcancel false true (by decide) a b
  have h₁ := hcancel true false (by decide) a b
  unfold ghzDensity fairBitMixture
  linear_combination (1/2 : ℂ) * h₀ + (1/2 : ℂ) * h₁

end Nightfall.GEv6.PauliGHZ
