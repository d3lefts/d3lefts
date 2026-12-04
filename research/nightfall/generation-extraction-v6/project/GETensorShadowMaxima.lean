import GETensorShadowThreshold

/-! The finite maxima in the statement of §11.1, with attaining
witnesses rather than unnamed supremum side conditions. -/
namespace Nightfall.GEv6.TensorAxis
open Finset

noncomputable def axisCliqueSizes (L k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (Fintype.card (SecretAt L)+1)).filter fun n =>
    ∃ S : Finset (SecretAt L), S.Nonempty ∧ S.card = n ∧
      ∀ f ∈ S, ∀ g ∈ S, InTensorRankBall L k (f+g)

theorem axis_clique_size_mem (L k : ℕ) (S : Finset (SecretAt L)) (hs : S.Nonempty)
    (hc : ∀ f ∈ S, ∀ g ∈ S, InTensorRankBall L k (f+g)) :
    S.card ∈ axisCliqueSizes L k := by
  classical
  unfold axisCliqueSizes
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S)),
    ⟨S,hs,rfl,hc⟩⟩

private theorem axis_clique_sizes_nonempty (L k : ℕ) : (axisCliqueSizes L k).Nonempty := by
  classical
  have hs : ({(0 : SecretAt L)} : Finset (SecretAt L)).Nonempty := ⟨0,Finset.mem_singleton_self _⟩
  refine ⟨_,axis_clique_size_mem L k {0} hs ?_⟩
  intro f hf g hg
  rw [Finset.mem_singleton.mp hf,Finset.mem_singleton.mp hg,add_zero]
  exact tensor_rank_ball_zero L k

noncomputable def axisCliqueMax (L k : ℕ) : ℕ :=
  (axisCliqueSizes L k).max' (axis_clique_sizes_nonempty L k)

theorem axis_clique_max_attained (L k : ℕ) :
    ∃ S : Finset (SecretAt L), S.Nonempty ∧ S.card = axisCliqueMax L k ∧
      ∀ f ∈ S, ∀ g ∈ S, InTensorRankBall L k (f+g) := by
  classical
  have hm : axisCliqueMax L k ∈ axisCliqueSizes L k :=
    Finset.max'_mem _ _
  unfold axisCliqueSizes at hm
  exact (Finset.mem_filter.mp hm).2

noncomputable def axisAvoidingDimensions (L k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (Module.finrank (ZMod 2) (SecretAt L)+1)).filter fun n =>
    ∃ H : Submodule (ZMod 2) (SecretAt L), Module.finrank (ZMod 2) H = n ∧
      ∀ f ∈ H, f ≠ 0 → ¬ InTensorRankBall L k f

theorem axis_avoiding_dimension_mem (L k : ℕ) (H : Submodule (ZMod 2) (SecretAt L))
    (ha : ∀ f ∈ H, f ≠ 0 → ¬ InTensorRankBall L k f) :
    Module.finrank (ZMod 2) H ∈ axisAvoidingDimensions L k := by
  classical
  unfold axisAvoidingDimensions
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le H)),
    ⟨H,rfl,ha⟩⟩

private theorem axis_avoiding_dimensions_nonempty (L k : ℕ) :
    (axisAvoidingDimensions L k).Nonempty := by
  classical
  refine ⟨_,axis_avoiding_dimension_mem L k ⊥ ?_⟩
  intro f hf hn
  have hzero : f = 0 := by simpa using hf
  exact (hn hzero).elim

noncomputable def axisAvoidingMax (L k : ℕ) : ℕ :=
  (axisAvoidingDimensions L k).max' (axis_avoiding_dimensions_nonempty L k)

theorem axis_avoiding_max_attained (L k : ℕ) :
    ∃ H : Submodule (ZMod 2) (SecretAt L), Module.finrank (ZMod 2) H = axisAvoidingMax L k ∧
      ∀ f ∈ H, f ≠ 0 → ¬ InTensorRankBall L k f := by
  classical
  have hm : axisAvoidingMax L k ∈ axisAvoidingDimensions L k :=
    Finset.max'_mem _ _
  unfold axisAvoidingDimensions at hm
  exact (Finset.mem_filter.mp hm).2

noncomputable def axisLogBits (x : ℝ) : ℝ := Real.log x / Real.log 2

theorem axis_shadow_maxima_bounds (L k : ℕ) (hk : 3 ≤ k)
    (u : SecretAt (L+1) → ℝ) (a : ℝ) (hu : ∀ x, u x = a) (hu1 : ∑ x, u x = 1) :
    axisLogBits ((tensorFrequencyTests (L+1) (k/2)).card : ℝ) ≤
      axisLogBits (axisCliqueMax (L+1) k) ∧
    axisLogBits (axisCliqueMax (L+1) k) ≤ axisShadowBits (L+1) k u ∧
    axisShadowBits (L+1) k u ≤
      min (axisLogBits ((tensorFrequencyTests (L+1) k).card : ℝ))
        ((Module.finrank (ZMod 2) (SecretAt (L+1)) : ℝ) - (axisAvoidingMax (L+1) k : ℝ)) := by
  classical
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let R := (Finset.univ : Finset (SecretAt (L+1))).filter (InTensorRankBall (L+1) (k/2))
  have hn : R.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,tensor_rank_ball_zero _ _⟩⟩
  have hc : ∀ f ∈ R, ∀ g ∈ R, InTensorRankBall (L+1) k (f+g) := by
    intro f hf g hg
    exact tensor_rank_half_radius_clique (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2
  have hr : (tensorFrequencyTests (L+1) (k/2)).card = R.card := by
    unfold tensorFrequencyTests
    exact Finset.card_image_of_injective _ (axis_frequency_injective _)
  obtain ⟨S,hS,hs,hcl⟩ := axis_clique_max_attained (L+1) k
  obtain ⟨H,hH,ha⟩ := axis_avoiding_max_attained (L+1) k
  obtain ⟨v,hv,_⟩ := axis_uniform_ambient_sparse_upper L k hk u a hu hu1
  have hrmax : R.card ≤ axisCliqueMax (L+1) k :=
    Finset.le_max' _ _ (axis_clique_size_mem _ _ R hn hc)
  have hpos : 0 < (R.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  have hl (z : ℝ) (hz : z ∈ axisAmbientValues (L+1) k u) :
      Real.log (S.card : ℝ) ≤ z := by
    rw [axis_uniform_value_sets L k hk u a hu hu1] at hz
    exact axis_zero_moment_clique_lower _ _ z hz S hS hcl
  refine ⟨?_,?_,le_min ?_ ?_⟩
  · unfold axisLogBits
    rw [hr]
    exact div_le_div_of_nonneg_right (Real.log_le_log hpos (by exact_mod_cast hrmax)) hlog.le
  · unfold axisLogBits axisShadowBits
    rw [← hs]
    exact div_le_div_of_nonneg_right (le_csInf ⟨v,hv⟩ hl) hlog.le
  · exact div_le_div_of_nonneg_right (axis_uniform_ambient_infimum_bounds L k hk u a hu hu1).2 hlog.le
  · rw [← hH]
    exact axis_shadow_bits_upper_of_avoiding_space L k hk u a hu hu1 H ha

end Nightfall.GEv6.TensorAxis
