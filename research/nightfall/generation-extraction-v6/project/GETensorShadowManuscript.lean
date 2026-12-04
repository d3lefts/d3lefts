import GETensorShadowMaxima
import GETensorShadowShort

/-! The bit-normalized statements of frozen v6 §11.1 in the ambient
scalar-marginal model. Depth is positive (written as L+1 below). -/
namespace Nightfall.GEv6.TensorAxis
open Finset

theorem axis_clique_max_upper (L k : ℕ) (S : Finset (SecretAt L)) (hs : S.Nonempty)
    (hc : ∀ f ∈ S, ∀ g ∈ S, InTensorRankBall L k (f+g)) :
    S.card ≤ axisCliqueMax L k :=
  Finset.le_max' _ _ (axis_clique_size_mem L k S hs hc)

theorem axis_avoiding_max_upper (L k : ℕ) (H : Submodule (ZMod 2) (SecretAt L))
    (ha : ∀ f ∈ H, f ≠ 0 → ¬ InTensorRankBall L k f) :
    Module.finrank (ZMod 2) H ≤ axisAvoidingMax L k :=
  Finset.le_max' _ _ (axis_avoiding_dimension_mem L k H ha)

theorem axis_secret_finrank (L : ℕ) :
    Module.finrank (ZMod 2) (SecretAt L) = 2^L := by
  change Module.finrank (ZMod 2) (BasisSites L → ZMod 2) = 2^L
  rw [Module.finrank_fintype_fun_eq_card,basis_sites_card]

noncomputable abbrev axisUniformShadowBits (L k : ℕ) : ℝ :=
  axisShadowBits L k (uniformFiniteLaw (SecretAt L))

theorem manuscript_shadow_entropy_bounds (L k : ℕ) (hk : 3 ≤ k) :
    axisLogBits ((tensorFrequencyTests (L+1) (k/2)).card : ℝ) ≤
      axisLogBits (axisCliqueMax (L+1) k) ∧
    axisLogBits (axisCliqueMax (L+1) k) ≤ axisUniformShadowBits (L+1) k ∧
    axisUniformShadowBits (L+1) k ≤
      min (axisLogBits ((tensorFrequencyTests (L+1) k).card : ℝ))
        ((2^(L+1) : ℕ) - (axisAvoidingMax (L+1) k : ℝ)) := by
  simpa only [axis_secret_finrank] using
    axis_shadow_maxima_bounds L k hk (uniformFiniteLaw (SecretAt (L+1))) _
      (fun _ => rfl) (uniform_finite_law_total _)

theorem manuscript_shadow_complementary_exact (L k : ℕ) (hk : 3 ≤ k)
    (J H : Submodule (ZMod 2) (SecretAt (L+1)))
    (hj : ∀ f ∈ J, InTensorRankBall (L+1) k f)
    (ha : ∀ f ∈ H, f ≠ 0 → ¬ InTensorRankBall (L+1) k f)
    (hd : Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) H = 2^(L+1)) :
    axisUniformShadowBits (L+1) k = Module.finrank (ZMod 2) J := by
  exact axis_shadow_bits_exact_of_complementary_spaces L k hk
    (uniformFiniteLaw (SecretAt (L+1))) _ (fun _ => rfl) (uniform_finite_law_total _)
    J H hj ha (hd.trans (axis_secret_finrank (L+1)).symm)

theorem manuscript_shadow_saturation (L k : ℕ) :
    axisUniformShadowBits (L+1) k = (2^(L+1) : ℕ) ↔ max 3 (axisMaximumRank (L+1)) ≤ k := by
  by_cases hk : 3 ≤ k
  · simpa only [axis_secret_finrank] using
      axis_shadow_bits_saturates_iff_maximum L k hk (uniformFiniteLaw (SecretAt (L+1))) _
        (fun _ => rfl) (uniform_finite_law_total _)
  · have hzero : axisUniformShadowBits (L+1) k = 0 :=
      axis_uniform_shadow_bits_short_zero (L+1) k (by omega)
    rw [hzero]
    constructor
    · intro h
      have hp : (0 : ℝ) < ((2^(L+1) : ℕ) : ℝ) := by positivity
      exact (hp.ne' h.symm).elim
    · intro h
      exact (hk ((max_le_iff.mp h).1)).elim

end Nightfall.GEv6.TensorAxis
