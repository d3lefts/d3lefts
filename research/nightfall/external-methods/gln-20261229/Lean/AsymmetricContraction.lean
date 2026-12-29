import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open scoped BigOperators
namespace Nightfall.GLN
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {K : Type*} [Field K] [CharZero K]

def pair (L : ι → ℤ) (T : ι → K) : K := ∑ i, (L i : K) * T i
def near (h : ℝ) (F : Set (ι → ℤ)) (T : ι → K) : Prop :=
  ∀ L : ι → ℤ, (∀ i, |(L i : ℝ)| ≤ h) →
    (∀ f ∈ F, pair L (fun i => (f i : K)) = 0) → pair L T = 0

def contract (L : ι → κ → ℤ) (z : κ → ℤ) : ι → ℤ :=
  fun i => ∑ j, L i j * z j

def tensorPair (L : ι → κ → ℤ) (T : ι → K) (U : κ → K) : K :=
  ∑ i, ∑ j, (L i j : K) * T i * U j

def realPair (L : ι → κ → ℤ) (f : ι → ℤ) (v : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, (L i j : ℝ) * (f i : ℝ) * v j

theorem pair_contract_eq_tensorPair (L : ι → κ → ℤ) (T : ι → K) (z : κ → ℤ) :
    pair (contract L z) T = tensorPair L T (fun j => (z j : K)) := by
  classical
  unfold pair contract tensorPair
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem integral_zero_of_abs_lt_one (a : ℤ) (h : |(a : ℝ)| < 1) : a = 0 := by
  rw [abs_lt] at h
  have h₁ : -1 < a := by exact_mod_cast h.1
  have h₂ : a < 1 := by exact_mod_cast h.2
  omega

theorem finite_sum_abs_le {α : Type*} [Fintype α] (x : α → ℝ) (b : ℝ)
    (h : ∀ i, |x i| ≤ b) :
    |∑ i, x i| ≤ (Fintype.card α : ℝ) * b := by
  classical
  calc
    |∑ i, x i| ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : α, b := Finset.sum_le_sum fun i _ => h i
    _ = (Fintype.card α : ℝ) * b := by simp

/-- Integral contraction: a near dictionary point with a centered approximant induces
a bounded exact annihilator of the first factor. -/
theorem contraction_bound
    (L : ι → κ → ℤ) (z : κ → ℤ) (F : Set (ι → ℤ))
    (m ε : ℝ) (hm : 2 ≤ m) (he : 0 ≤ ε)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (v : κ → ℝ) (hv : ∀ j, |v j| ≤ m^2/2)
    (hclose : ∀ j, |(z j : ℝ) - v j| ≤ ε)
    (hann : ∀ f ∈ F, realPair L f v = 0)
    (hsmall : m^4 * ε < 1) (hheight : m^2 * (m^2/2+ε) ≤ m^4) :
    (∀ i, |(contract L z i : ℝ)| ≤ m^4) ∧
    (∀ f ∈ F, pair (contract L z) (fun i => (f i : K)) = 0) := by
  classical
  have hm0 : 0 ≤ m := by linarith
  have hz : ∀ j, |(z j : ℝ)| ≤ m^2/2+ε := by
    intro j
    calc
      |(z j : ℝ)| = |((z j : ℝ)-v j)+v j| := by ring_nf
      _ ≤ |(z j : ℝ)-v j| + |v j| := abs_add_le _ _
      _ ≤ m^2/2+ε := by linarith [hclose j, hv j]
  constructor
  · intro i
    unfold contract
    push_cast
    calc
      |∑ j, (L i j : ℝ) * (z j : ℝ)| ≤ (Fintype.card κ : ℝ) * (m*(m^2/2+ε)) := by
        apply finite_sum_abs_le
        intro j
        rw [abs_mul]
        gcongr
        · exact hL i j
        · exact hz j
      _ ≤ m^2*(m^2/2+ε) := by
        rw [pow_two, mul_assoc]
        gcongr
      _ ≤ m^4 := hheight
  · intro f hf
    have hd : realPair L f (fun j => (z j : ℝ) - v j) =
        realPair L f (fun j => (z j : ℝ)) - realPair L f v := by
      unfold realPair
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hzero := hann f hf
    have hb : |realPair L f (fun j => (z j : ℝ) - v j)| ≤ m^4*ε := by
      unfold realPair
      calc
        |∑ i, ∑ j, (L i j : ℝ) * (f i : ℝ) * ((z j : ℝ)-v j)| ≤
            (Fintype.card ι : ℝ) * ((Fintype.card κ : ℝ) * (m*m*ε)) := by
          apply finite_sum_abs_le
          intro i
          apply finite_sum_abs_le
          intro j
          simp_rw [abs_mul]
          gcongr
          · exact hL i j
          · exact hF f hf i
          · exact hclose j
        _ ≤ m * (m*(m*m*ε)) := by gcongr
        _ = m^4*ε := by ring
    have hi : |((∑ i, contract L z i * f i : ℤ) : ℝ)| < 1 := by
      have heq : realPair L f (fun j => (z j : ℝ)) =
          ((∑ i, contract L z i * f i : ℤ) : ℝ) := by
        unfold realPair contract
        push_cast
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [hd, hzero, sub_zero, heq] at hb
      exact lt_of_le_of_lt hb hsmall
    have hz₀ := integral_zero_of_abs_lt_one _ hi
    unfold pair
    have hc := congrArg (fun a : ℤ => (a : K)) hz₀
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero] using hc

/-- One-sided tensor transfer from verified approximate generators, over any
characteristic-zero field. Analytic generator existence is a separate premise. -/
theorem asymmetric_transfer_from_generators
    (L : ι → κ → ℤ) (F : Set (ι → ℤ)) (Z : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (m ε : ℝ)
    (hm : 2 ≤ m) (he : 0 ≤ ε)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hT : near (m^4) F T)
    (hsmall : m^4*ε < 1) (hheight : m^2 * (m^2/2+ε) ≤ m^4)
    (hZ : ∀ z ∈ Z, ∃ v : κ → ℝ,
      (∀ j, |v j| ≤ m^2/2) ∧
      (∀ j, |(z j : ℝ)-v j| ≤ ε) ∧
      (∀ f ∈ F, realPair L f v = 0))
    (c : (κ → ℤ) → K) (hU : ∀ j, U j = ∑ z ∈ Z, c z * (z j : K)) :
    tensorPair L T U = 0 := by
  classical
  have hpoint : ∀ z ∈ Z, tensorPair L T (fun j => (z j : K)) = 0 := by
    intro z hz
    obtain ⟨v, hv, hclose, hann⟩ := hZ z hz
    obtain ⟨hb, ha⟩ := contraction_bound (K := K) L z F m ε hm he hI hJ hL hF v hv hclose hann hsmall hheight
    rw [← pair_contract_eq_tensorPair]
    exact hT _ hb ha
  calc
    tensorPair L T U = ∑ z ∈ Z, c z * tensorPair L T (fun j => (z j : K)) := by
      unfold tensorPair
      simp_rw [hU, Finset.mul_sum]
      calc
        _ = ∑ i, ∑ z ∈ Z, ∑ j, (L i j : K) * T i * (c z * (z j : K)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
        _ = ∑ z ∈ Z, ∑ i, ∑ j, (L i j : K) * T i * (c z * (z j : K)) := by
          rw [Finset.sum_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro z hz
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = 0 := Finset.sum_eq_zero fun z hz => by rw [hpoint z hz, mul_zero]

#print axioms Nightfall.GLN.contraction_bound
#print axioms Nightfall.GLN.asymmetric_transfer_from_generators
end Nightfall.GLN
