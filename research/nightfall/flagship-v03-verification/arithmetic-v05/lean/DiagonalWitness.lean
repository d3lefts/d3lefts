import PrimeWitness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace Nightfall.FiniteClassification

private lemma pow_eq_one_of_dvd {K : Type*} [Monoid K] {x : K} {q Q : ℕ}
    (hx : x^q = 1) (h : q ∣ Q) : x^Q = 1 := by
  obtain ⟨k,rfl⟩ := h
  rw [pow_mul,hx,one_pow]

private lemma zpow_pow_eq_one {K : Type*} [Field K] (x : K) (Q : ℕ)
    (h : x^Q = 1) (e : ℤ) : (x^e)^Q = 1 := by
  cases e with
  | ofNat n =>
    change (x ^ (n : ℤ)) ^ Q = 1
    rw [zpow_natCast,pow_right_comm,h,one_pow]
  | negSucc n => rw [zpow_negSucc,inv_pow,pow_right_comm,h,one_pow,inv_one]

/-- Exact feasibility after the integer matrix has been diagonalized.
Only constrained coordinates and constant exclusions have to be tested.
Nonconstant exclusions all admit a single free-coordinate prime witness. -/
theorem diagonal_torus_feasible_iff {I B J K : Type*}
    [Fintype I] [Fintype B] [Field K] [CharZero K]
    (d : I → ℕ) (hd : ∀ i, 0 < d i) (q : ℕ) (hq : 0 < q)
    (ζ : I → K) (hζ : ∀ i, ζ i ^ q = 1)
    (u ω : J → K) (hu : ∀ j, u j ^ q = 1) (hw : ∀ j, ω j ^ q = 1)
    (A : J → I → ℤ) (E : J → B → ℤ) :
    (∃ y : I → K, ∃ x : B → K, (∀ i, y i ^ d i = ζ i) ∧ (∀ b, x b ≠ 0) ∧
      ∀ j, (u j * (∏ i : I, y i ^ A j i)) * (∏ b : B, x b ^ E j b) ≠ ω j) ↔
    (∃ y : I → K, (∀ i, y i ^ d i = ζ i) ∧
      ∀ j, (∀ b, E j b = 0) → u j * (∏ i : I, y i ^ A j i) ≠ ω j) := by
  classical
  constructor
  · rintro ⟨y,x,hy,_,h⟩
    exact ⟨y,hy,fun j he => by simpa only [he,zpow_zero,Finset.prod_const_one,mul_one] using h j⟩
  · rintro ⟨y,hy,h⟩
    let Q : ℕ := q * ∏ i : I, d i
    have hQ : 0 < Q := Nat.mul_pos hq (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => (hd i).ne')))
    have hqQ : q ∣ Q := dvd_mul_right _ _
    have hyQ (i : I) : y i ^ Q = 1 := by
      have hbase : y i ^ (q*d i) = 1 := by rw [Nat.mul_comm q,pow_mul,hy i,hζ i]
      exact pow_eq_one_of_dvd hbase (Nat.mul_dvd_mul_left _ (Finset.dvd_prod_of_mem d (Finset.mem_univ i)))
    let v : J → K := fun j => u j * (∏ i : I, y i ^ A j i)
    have hv (j : J) : v j ^ Q = 1 := by
      simp only [v,mul_pow,← Finset.prod_pow,pow_eq_one_of_dvd (hu j) hqQ,
        zpow_pow_eq_one _ Q (hyQ _) _,Finset.prod_const_one,mul_one]
    have hω (j : J) : ω j ^ Q = 1 := pow_eq_one_of_dvd (hw j) hqQ
    obtain ⟨x,hx,hE⟩ := (free_torus_exclusions_iff E v ω Q hQ hv hω).mpr h
    exact ⟨y,x,hy,hx,hE⟩

#print axioms diagonal_torus_feasible_iff

/-- The bounded root list supplied by the coefficient field suffices for
an exhaustive finite test of the diagonal torus branch. A field-specific
procedure for supplying the complete root list is outside this lemma. -/
theorem diagonal_torus_feasible_iff_finite_candidates {I B J K : Type*}
    [Fintype I] [Fintype B] [Field K] [CharZero K]
    (d : I → ℕ) (hd : ∀ i, 0 < d i) (q : ℕ) (hq : 0 < q)
    (ζ : I → K) (hζ : ∀ i, ζ i ^ q = 1)
    (u ω : J → K) (hu : ∀ j, u j ^ q = 1) (hw : ∀ j, ω j ^ q = 1)
    (A : J → I → ℤ) (E : J → B → ℤ)
    (T : Finset K) (hT : ∀ z : K, z ^ (q * ∏ i : I, d i) = 1 → z ∈ T) :
    (∃ y : I → K, ∃ x : B → K, (∀ i, y i ^ d i = ζ i) ∧ (∀ b, x b ≠ 0) ∧
      ∀ j, (u j * (∏ i : I, y i ^ A j i)) * (∏ b : B, x b ^ E j b) ≠ ω j) ↔
    (∃ y : I → T, (∀ i, (y i : K) ^ d i = ζ i) ∧
      ∀ j, (∀ b, E j b = 0) → u j * (∏ i : I, (y i : K) ^ A j i) ≠ ω j) := by
  classical
  rw [diagonal_torus_feasible_iff d hd q hq ζ hζ u ω hu hw A E]
  constructor
  · rintro ⟨y,hy,h⟩
    have hyT (i : I) : y i ∈ T := by
      apply hT
      have hb : y i^(q*d i) = 1 := by rw [Nat.mul_comm q,pow_mul,hy i,hζ i]
      exact pow_eq_one_of_dvd hb
        (Nat.mul_dvd_mul_left _ (Finset.dvd_prod_of_mem d (Finset.mem_univ i)))
    exact ⟨fun i => ⟨y i,hyT i⟩,hy,h⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨fun i => (y i : K),hy,h⟩

#print axioms diagonal_torus_feasible_iff_finite_candidates
end Nightfall.FiniteClassification
