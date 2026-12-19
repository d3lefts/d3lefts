import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Algebra Module
namespace Nightfall.FiniteClassification

variable {K I : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
  [Fintype I] [DecidableEq I] [DecidableEq K]

theorem trace_root_mul_integral (b : K) (hb : IsIntegral ℤ b) (z : K)
    (n : ℕ) (hn : 0 < n) (hz : z^n = 1) :
    ∃ t : ℤ, (t : ℚ) = Algebra.trace ℚ K (z*b) := by
  have hzI : IsIntegral ℤ z := IsIntegral.of_pow hn (hz.symm ▸ isIntegral_one)
  have ht : IsIntegral ℤ (trace ℚ K (z*b)) := Algebra.isIntegral_trace (R := ℤ) (L := ℚ) (hzI.mul hb)
  exact IsIntegrallyClosed.algebraMap_eq_of_integral ht

theorem trace_root_mul_bound (b z : K) (n : ℕ) (hn : 0 < n) (hz : z^n = 1)
    (B : ℝ) (hB : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ b‖ ≤ B) :
    |(trace ℚ K (z*b) : ℝ)| ≤ (finrank ℚ K : ℝ)*B := by
  have hσ (σ : K →ₐ[ℚ] ℂ) : ‖σ z‖ = 1 := by
    have hh := congrArg norm (show (σ z)^n = 1 by simpa [← map_pow] using congrArg σ hz)
    simp only [norm_pow,norm_one] at hh
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp (by simpa using hh)
  have he : algebraMap ℚ ℂ (trace ℚ K (z*b)) = ∑ σ : K →ₐ[ℚ] ℂ, σ (z*b) :=
    trace_eq_sum_embeddings ℂ
  have hcast : ‖algebraMap ℚ ℂ (trace ℚ K (z*b))‖ = |(trace ℚ K (z*b) : ℝ)| := by
    simp
  rw [← hcast,he]
  calc
    _ ≤ ∑ σ : K →ₐ[ℚ] ℂ, ‖σ (z*b)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : K →ₐ[ℚ] ℂ, B := by
      apply Finset.sum_le_sum
      intro σ _
      simpa [map_mul,norm_mul,hσ σ] using hB σ
    _ = _ := by simp [AlgHom.card]

/-- Trace-dual reconstruction is the inverse of the Gram system. -/
noncomputable def fromTrace (b : Basis I ℚ K) (t : I → ℤ) : K :=
  ∑ i : I, (t i : ℚ) • b.traceDual i

theorem fromTrace_eq (b : Basis I ℚ K) (t : I → ℤ) (z : K)
    (ht : ∀ i, (t i : ℚ) = trace ℚ K (z * b i)) : fromTrace b t = z := by
  unfold fromTrace
  simp_rw [ht,← traceForm_apply,← Basis.traceDual_repr_apply]
  exact b.traceDual.sum_repr z

/-- Every candidate can be obtained using the rational inverse of the
ordinary Gram matrix; this is the same reconstruction as the dual basis. -/
theorem trace_gram_system (b : Basis I ℚ K) (z : K) (i : I) :
    (∑ j : I, trace ℚ K (b j * b i) * b.repr z j) = trace ℚ K (z*b i) := by
  conv_rhs => rw [← b.sum_repr z]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ => mul_comm ..)

def traceBox (C : I → ℤ) : Finset (I → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (-(C i)) (C i)

noncomputable def traceCandidates (b : Basis I ℚ K) (C : I → ℤ) : Finset K :=
  (traceBox C).image (fromTrace b)

theorem root_mem_traceCandidates (b : Basis I ℚ K) (C : I → ℤ)
    (hb : ∀ i, IsIntegral ℤ (b i))
    (hC : ∀ i (σ : K →ₐ[ℚ] ℂ), (finrank ℚ K : ℝ) * ‖σ (b i)‖ ≤ C i)
    (z : K) (n : ℕ) (hn : 0 < n) (hz : z^n = 1) :
    z ∈ traceCandidates b C := by
  classical
  choose t ht using fun i => trace_root_mul_integral (b i) (hb i) z n hn hz
  refine Finset.mem_image.mpr ⟨t,Fintype.mem_piFinset.mpr (fun i => ?_),fromTrace_eq b t z ht⟩
  have hd : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hB (σ : K →ₐ[ℚ] ℂ) : ‖σ (b i)‖ ≤ (C i : ℝ) / (finrank ℚ K : ℝ) := by
    apply (le_div_iff₀ hd).mpr
    simpa only [mul_comm] using hC i σ
  have hbound := trace_root_mul_bound (b i) z n hn hz _ hB
  rw [← ht i] at hbound
  push_cast at hbound
  have heq : (finrank ℚ K : ℝ) * ((C i : ℝ) / (finrank ℚ K : ℝ)) = (C i : ℝ) := by field_simp
  have hh : |(t i : ℝ)| ≤ (C i : ℝ) := heq ▸ hbound
  exact Finset.mem_Icc.mpr (by exact_mod_cast (abs_le.mp hh))

noncomputable def traceRoots (b : Basis I ℚ K) (C : I → ℤ) (n : ℕ) : Finset K :=
  (traceCandidates b C).filter fun z => z^n = 1

theorem mem_traceRoots_iff (b : Basis I ℚ K) (C : I → ℤ)
    (hb : ∀ i, IsIntegral ℤ (b i))
    (hC : ∀ i (σ : K →ₐ[ℚ] ℂ), (finrank ℚ K : ℝ) * ‖σ (b i)‖ ≤ C i)
    (n : ℕ) (hn : 0 < n) (z : K) :
    z ∈ traceRoots b C n ↔ z^n = 1 :=
  Finset.mem_filter.trans ⟨And.right, fun hz => ⟨root_mem_traceCandidates b C hb hC z n hn hz,hz⟩⟩

#print axioms trace_gram_system
#print axioms mem_traceRoots_iff
end Nightfall.FiniteClassification
