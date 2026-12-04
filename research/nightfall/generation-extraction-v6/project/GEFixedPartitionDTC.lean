import GEParallelOptimum

namespace Nightfall.GEv6.FixedPartition
open Finset Real
open Nightfall.GEv6.LocalMove Nightfall.GEv6.Parallel Nightfall.GEv6.ParallelOptimum
open Classical
noncomputable section

variable {n : ℕ} {β : Type} [Fintype β] [DecidableEq β]
variable (C : Submodule (ZMod 2) (Word n)) (blk : Fin n → β)

/-- Support of a uniform codeword conditioned on every coordinate outside block b. -/
def outsideFiber (b : β) (x : Word n) : Finset (Word n) :=
  (codeSet C).filter (fun y => ∀ i, blk i ≠ b → y i = x i)

theorem outsideFiber_coset (b : β) (x : C) :
    outsideFiber C blk b x.val = cosetSet (blockCode C blk b) x.val := by
  classical
  ext y
  simp only [outsideFiber, codeSet, cosetSet, mem_filter, mem_univ, true_and, mem_blockCode]
  constructor
  · rintro ⟨hy, he⟩
    refine ⟨C.sub_mem hy x.property, ?_⟩
    funext i
    by_cases hi : blk i = b
    · simp [mask_apply, hi]
    · simp [mask_apply, hi, Pi.sub_apply, he i hi]
  · rintro ⟨hd, hm⟩
    constructor
    · have he : y = (y - x.val) + x.val := by abel
      rw [he]
      exact C.add_mem hd x.property
    · intro i hi
      have he := congrFun hm i
      have hz : (0 : ZMod 2) = y i - x.val i := by
        simpa only [mask_apply, if_neg hi, Pi.sub_apply] using he
      exact sub_eq_zero.mp hz.symm

theorem outsideFiber_entropy (b : β) (x : C) :
    entropy (unif (outsideFiber C blk b x.val)) =
      (Module.finrank (ZMod 2) (blockCode C blk b) : ℝ) * log 2 := by
  rw [outsideFiber_coset, unif_entropy _ (cosetSet_nonempty _ _), cosetSet_card]
  push_cast
  rw [Real.log_pow]

/-- Averaging the conditional entropy over the uniform codeword weights each
outside observation by its probability, including repeated observations. -/
def blockConditionalEntropy (b : β) : ℝ :=
  (∑ x : C, entropy (unif (outsideFiber C blk b x.val))) / (Fintype.card C : ℝ)

theorem blockConditionalEntropy_eq (b : β) :
    blockConditionalEntropy C blk b =
      (Module.finrank (ZMod 2) (blockCode C blk b) : ℝ) * log 2 := by
  unfold blockConditionalEntropy
  simp_rw [outsideFiber_entropy]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hp : (Fintype.card C : ℝ) ≠ 0 := by positivity
  field_simp

theorem fixed_partition_dtc :
    entropy (uniformCode C) - ∑ b, blockConditionalEntropy C blk b =
      ((Module.finrank (ZMod 2) C : ℝ) -
        ∑ b, (Module.finrank (ZMod 2) (blockCode C blk b) : ℝ)) * log 2 := by
  rw [uniformCode_entropy]
  simp_rw [blockConditionalEntropy_eq]
  rw [← Finset.sum_mul]
  ring

end
end Nightfall.GEv6.FixedPartition
