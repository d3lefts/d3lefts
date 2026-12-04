import GETensorShadowDimension

/-! The exact rank threshold for saturation of the actual ambient Wyner infimum. -/
namespace Nightfall.GEv6.TensorAxis
open Finset

private theorem axis_rank_ball_full_exists (L : ℕ) :
    ∃ k : ℕ, ∀ f : SecretAt L, InTensorRankBall L k f :=
  ⟨2^L, all_tensor_frequencies_in_rank_ball L⟩

noncomputable def axisMaximumRank (L : ℕ) : ℕ := by
  classical
  exact Nat.find (axis_rank_ball_full_exists L)

theorem axis_rank_ball_full_iff_maximum (L k : ℕ) :
    (∀ f : SecretAt L, InTensorRankBall L k f) ↔ axisMaximumRank L ≤ k := by
  classical
  unfold axisMaximumRank
  constructor
  · intro h
    exact Nat.find_min' (axis_rank_ball_full_exists L) h
  · intro hk f
    exact tensor_rank_ball_mono hk (Nat.find_spec (axis_rank_ball_full_exists L) f)

theorem axis_rank_ball_card_lt_of_not_full (L k : ℕ)
    (h : ¬ ∀ f : SecretAt L, InTensorRankBall L k f) :
    (tensorFrequencyTests L k).card < Fintype.card (SecretAt L) := by
  classical
  let S := (Finset.univ : Finset (SecretAt L)).filter (InTensorRankBall L k)
  have hs : S.card < (Finset.univ : Finset (SecretAt L)).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_univ _,?_⟩
    intro he
    apply h
    intro f
    have hf : f ∈ S := by rw [he]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp hf).2
  have hcard : (tensorFrequencyTests L k).card = S.card := by
    unfold tensorFrequencyTests
    exact Finset.card_image_of_injective _ (axis_frequency_injective L)
  simpa only [hcard,Finset.card_univ] using hs

theorem axis_shadow_bits_saturates_iff_rank_ball_full (L k : ℕ) (hk : 3 ≤ k)
    (u : SecretAt (L+1) → ℝ) (a : ℝ) (hu : ∀ x, u x = a) (hu1 : ∑ x, u x = 1) :
    axisShadowBits (L+1) k u = (Module.finrank (ZMod 2) (SecretAt (L+1)) : ℝ) ↔
      ∀ f : SecretAt (L+1), InTensorRankBall (L+1) k f := by
  classical
  let M : ℝ := Fintype.card (SecretAt (L+1))
  have hM : Real.log M = (Module.finrank (ZMod 2) (SecretAt (L+1)) : ℝ) * Real.log 2 :=
    binary_finrank_log_card (SecretAt (L+1))
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨v,hv,hvle⟩ := axis_uniform_ambient_sparse_upper L k hk u a hu hu1
  have hl := axis_uniform_ambient_half_radius_lower L k hk u a hu hu1
  rw [axisShadowBits,div_eq_iff hp.ne',← hM]
  constructor
  · intro he
    by_contra hn
    have hc := axis_rank_ball_card_lt_of_not_full (L+1) k hn
    have hpos : 0 < ((tensorFrequencyTests (L+1) k).card : ℝ) := by
      have hm : axisFrequency (L+1) 0 ∈ tensorFrequencyTests (L+1) k :=
        (tensor_axis_frequency_mem_tests (L+1) k 0).mpr (tensor_rank_ball_zero _ _)
      exact_mod_cast Finset.card_pos.mpr ⟨_,hm⟩
    have hlt : ((tensorFrequencyTests (L+1) k).card : ℝ) < M := by
      dsimp [M]
      exact_mod_cast hc
    have hs' := (csInf_le ⟨_,hl⟩ hv).trans_lt (hvle.trans_lt (Real.log_lt_log hpos hlt))
    exact (ne_of_lt hs') he
  · intro h
    have hall := (axis_uniform_ambient_forces_full_entropy_iff L k hk u a hu hu1).mpr h
    exact le_antisymm ((csInf_le ⟨_,hl⟩ hv).trans (hall v hv).le)
      (le_csInf ⟨v,hv⟩ (fun z hz => (hall z hz).ge))

theorem axis_shadow_bits_saturates_iff_maximum (L k : ℕ) (hk : 3 ≤ k)
    (u : SecretAt (L+1) → ℝ) (a : ℝ) (hu : ∀ x, u x = a) (hu1 : ∑ x, u x = 1) :
    axisShadowBits (L+1) k u = (Module.finrank (ZMod 2) (SecretAt (L+1)) : ℝ) ↔
      max 3 (axisMaximumRank (L+1)) ≤ k := by
  rw [axis_shadow_bits_saturates_iff_rank_ball_full L k hk u a hu hu1,
    axis_rank_ball_full_iff_maximum, max_le_iff]
  simp [hk]

end Nightfall.GEv6.TensorAxis
