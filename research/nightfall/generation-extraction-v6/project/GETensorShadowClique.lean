import GETensorShadowUniformBounds

/-! Exact all-depth ambient clique lower bound. The ordinary infimum bounds
below use explicit nonempty and lower-bounded feasible cost sets. -/
namespace Nightfall.GEv6.TensorAxis
open Finset
open Nightfall.StructuralInformation.T2UniformParseval

theorem axis_zero_moment_clique_lower (L k : ℕ) (v : ℝ)
    (hv : v ∈ axisZeroMomentValues L k)
    (S : Finset (SecretAt L)) (hS : S.Nonempty)
    (hc : ∀ f ∈ S, ∀ g ∈ S, InTensorRankBall L k (f+g)) :
    Real.log (S.card : ℝ) ≤ v := by
  classical
  obtain ⟨q,hq,hq1,hm,he⟩ := hv
  let T := S.image (axisFrequency L)
  have ht : T.Nonempty := by
    obtain ⟨f,hf⟩ := hS
    exact ⟨axisFrequency L f, Finset.mem_image.mpr ⟨f,hf,rfl⟩⟩
  have htc : ∀ s ∈ T, ∀ t ∈ T, s*t ∈ tensorFrequencyTests L k := by
    intro s hs t ht'
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht'
    rw [← axis_frequency_add L]
    exact (tensor_axis_frequency_mem_tests L k _).mpr (hc f hf g hg)
  have hzero : ∀ s ∈ tensorFrequencyTests L k, s ≠ 1 → |walshReal q s| ≤ 0 := by
    intro s hs hn
    obtain ⟨f,rfl⟩ := axis_frequency_surjective L s
    have hf : f ≠ 0 := by
      intro h
      exact hn (h ▸ axis_frequency_zero L)
    rw [hm f ((tensor_axis_frequency_mem_tests L k f).mp hs) hf, abs_zero]
  have h₂ (x : SecretAt L) : x+x=0 := by
    rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 by decide, zero_smul]
  have hcard : T.card = S.card :=
    Finset.card_image_of_injective _ (axis_frequency_injective L)
  have h := robust_binary_walsh_clique_entropy h₂ q hq hq1 _ T ht htc 0 (by simp) hzero
  simpa [hcard,he] using h

theorem axis_uniform_ambient_half_radius_lower (L k : ℕ) (hk : 3 ≤ k)
    (u : SecretAt (L+1) → ℝ) (a : ℝ) (hu : ∀ x, u x = a)
    (hu1 : ∑ x, u x = 1) (v : ℝ) (hv : v ∈ axisAmbientValues (L+1) k u) :
    Real.log ((tensorFrequencyTests (L+1) (k/2)).card : ℝ) ≤ v := by
  classical
  rw [axis_uniform_value_sets L k hk u a hu hu1] at hv
  let S := (Finset.univ : Finset (SecretAt (L+1))).filter (InTensorRankBall (L+1) (k/2))
  have hs : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,tensor_rank_ball_zero _ _⟩⟩
  have hcard : (tensorFrequencyTests (L+1) (k/2)).card = S.card := by
    unfold tensorFrequencyTests
    exact Finset.card_image_of_injective _ (axis_frequency_injective _)
  rw [hcard]
  apply axis_zero_moment_clique_lower (L+1) k v hv S hs
  intro f hf g hg
  exact tensor_rank_half_radius_clique (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2

theorem axis_uniform_ambient_infimum_bounds (L k : ℕ) (hk : 3 ≤ k)
    (u : SecretAt (L+1) → ℝ) (a : ℝ) (hu : ∀ x, u x = a)
    (hu1 : ∑ x, u x = 1) :
    Real.log ((tensorFrequencyTests (L+1) (k/2)).card : ℝ) ≤
      sInf (axisAmbientValues (L+1) k u) ∧
    sInf (axisAmbientValues (L+1) k u) ≤
      Real.log ((tensorFrequencyTests (L+1) k).card : ℝ) := by
  obtain ⟨v,hv,hb⟩ := axis_uniform_ambient_sparse_upper L k hk u a hu hu1
  have hl := axis_uniform_ambient_half_radius_lower L k hk u a hu hu1
  exact ⟨le_csInf ⟨v,hv⟩ hl, (csInf_le ⟨_,hl⟩ hv).trans hb⟩

end Nightfall.GEv6.TensorAxis
