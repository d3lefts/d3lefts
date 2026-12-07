import GEInfoTree
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace Nightfall.GEv6
open Finset
noncomputable section

def dsbsRow (p : ℝ) (b a : Fin 2) : ℝ := if a = b then 1-p else p

def dsbsHalf (_ : Fin 2) : ℝ := 1/2

def dsbsJoint (p : ℝ) (x : Fin 2 × Fin 2) : ℝ :=
  (1/2) * dsbsRow p x.1 x.2

def dsbsFirstGenerator (p : ℝ) (t : Fin 2) (x : Fin 2 × Fin 2) : ℝ :=
  (if x.1 = t then 1 else 0) * dsbsRow p t x.2

theorem dsbs_row_total (p : ℝ) (b : Fin 2) : ∑ a, dsbsRow p b a = 1 := by
  rw [Fin.sum_univ_two]
  fin_cases b <;> simp [dsbsRow] <;> ring

theorem dsbs_row_entropy (p : ℝ) (b : Fin 2) : entropy (dsbsRow p b) = Real.binEntropy p := by
  unfold entropy
  rw [Fin.sum_univ_two, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  fin_cases b <;> simp [dsbsRow, add_comm]

theorem dsbs_marginal_uniform (p : ℝ) : mixture dsbsHalf (dsbsRow p) = dsbsHalf := by
  funext a
  unfold mixture
  rw [Fin.sum_univ_two]
  fin_cases a <;> simp [dsbsRow, dsbsHalf] <;> ring

/-- The mutual information of the DSBS is its exact entropy deficit, in nats. -/
theorem dsbs_block_information (p : ℝ) :
    generatorInfo dsbsHalf (dsbsRow p) = Real.log 2 - Real.binEntropy p := by
  unfold generatorInfo
  rw [dsbs_marginal_uniform]
  simp only [dsbs_row_entropy, Fin.sum_univ_two, dsbsHalf]
  have h : entropy (fun _ : Fin 2 => (1/2 : ℝ)) = Real.log 2 := by
    unfold entropy
    rw [Fin.sum_univ_two, ← Real.binEntropy_two_inv,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    norm_num
  change entropy dsbsHalf = Real.log 2 at h
  rw [h]
  ring

theorem dsbs_block_information_positive (p : ℝ) (hp : p < 1/2) :
    0 < generatorInfo dsbsHalf (dsbsRow p) := by
  rw [dsbs_block_information]
  apply sub_pos.mpr
  apply Real.binEntropy_lt_log_two.mpr
  intro h
  rw [h] at hp
  norm_num at hp

/-- Exact §7.2(f) witness: the first bit itself is a valid latent,
generating the original correlated pair and recoverable by that read. -/
theorem dsbs_first_bit_generator (p : ℝ) (hp : 0 < p) (hp1 : p < 1/2) :
    (∀ x, 0 < dsbsJoint p x) ∧
    (∑ t, dsbsHalf t = 1) ∧
    (∀ t x, 0 ≤ dsbsFirstGenerator p t x) ∧
    (∀ t, ∑ x, dsbsFirstGenerator p t x = 1) ∧
    mixture dsbsHalf (dsbsFirstGenerator p) = dsbsJoint p ∧
    (∀ t x, dsbsHalf t * dsbsFirstGenerator p t x ≠ 0 → x.1 = t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold dsbsJoint dsbsRow
    split <;> nlinarith
  · simp [Fin.sum_univ_two, dsbsHalf]
    <;> norm_num
  · intro t x
    unfold dsbsFirstGenerator dsbsRow
    split <;> split <;> nlinarith
  · intro t
    unfold dsbsFirstGenerator
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [← Finset.mul_sum, dsbs_row_total, mul_one]
    fin_cases t <;> simp [dsbsRow] <;> ring
  · funext x
    unfold mixture dsbsHalf dsbsFirstGenerator dsbsJoint
    rw [Fin.sum_univ_two]
    rcases x with ⟨a,b⟩
    fin_cases a <;> simp
  · intro t x h
    by_contra hn
    simp [dsbsFirstGenerator, hn] at h

end
end Nightfall.GEv6
