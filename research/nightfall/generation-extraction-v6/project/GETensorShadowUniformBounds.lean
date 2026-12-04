import GETensorAxisAmbientOptimum
import GETensorHiddenSaturation
import GETensorRankArithmetic
import GEShadowCaratheodory

/-! Transfer uniform rank-ball feasibility and the sparse entropy upper bound
back to the actual scalar-coordinate Wyner optimization. -/
namespace Nightfall.GEv6.TensorAxis
open Finset
open Nightfall.Route1Polylog
open Nightfall.ProductSpace.Mixture
open Nightfall.StructuralInformation.T2UniformParseval

def axisAmbientValues (L k : ℕ) (u : SecretAt L → ℝ) : Set ℝ :=
  {v | ∃ p : WordAt L → ℝ, (∀ w, 0 ≤ p w) ∧ (∑ w, p w = 1) ∧
    axisMatches L k p (finiteEntropyPush (evaluate L) u) ∧ wynerCI p = v}

def axisZeroMomentValues (L k : ℕ) : Set ℝ :=
  {v | ∃ q : SecretAt L → ℝ, (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧
    (∀ f : SecretAt L, InTensorRankBall L k f → f ≠ 0 →
      walshReal q (axisFrequency L f) = 0) ∧ entropy q = v}

theorem axis_uniform_value_sets (L k : ℕ) (hk : 3 ≤ k)
    (u : SecretAt (L+1) → ℝ) (a : ℝ) (hu : ∀ x, u x = a)
    (hu1 : ∑ x, u x = 1) :
    axisAmbientValues (L+1) k u = axisZeroMomentValues (L+1) k := by
  classical
  unfold axisAmbientValues axisZeroMomentValues
  rw [axis_matching_wyner_value_set L k hk u]
  ext v
  constructor
  · rintro ⟨q,hq,hq1,hm,he⟩
    exact ⟨q,hq,hq1,fun f hf hn => (hm f hf).trans
      (axis_uniform_secret_walsh_zero (L+1) u a hu f hn),he⟩
  · rintro ⟨q,hq,hq1,hm,he⟩
    refine ⟨q,hq,hq1,?_,he⟩
    intro f hf
    by_cases hz : f = 0
    · subst f
      rw [axis_frequency_zero]
      simpa [walshReal, sign] using hq1.trans hu1.symm
    · exact (hm f hf hz).trans (axis_uniform_secret_walsh_zero (L+1) u a hu f hz).symm

theorem axis_uniform_ambient_forces_full_entropy_iff (L k : ℕ) (hk : 3 ≤ k)
    (u : SecretAt (L+1) → ℝ) (a : ℝ) (hu : ∀ x, u x = a)
    (hu1 : ∑ x, u x = 1) :
    (∀ v ∈ axisAmbientValues (L+1) k u,
      v = Real.log (Fintype.card (SecretAt (L+1)) : ℝ)) ↔
      (∀ f : SecretAt (L+1), InTensorRankBall (L+1) k f) := by
  classical
  rw [axis_uniform_value_sets L k hk u a hu hu1]
  rw [← tensor_hidden_saturation_iff_rank_ball_full (L+1) k]
  constructor
  · intro h q hq hq1 hm
    exact h (entropy q) ⟨q,hq,hq1,hm,rfl⟩
  · intro h v hv
    obtain ⟨q,hq,hq1,hm,he⟩ := hv
    exact he.symm.trans (h q hq hq1 hm)

theorem axis_uniform_ambient_sparse_upper (L k : ℕ) (hk : 3 ≤ k)
    (u : SecretAt (L+1) → ℝ) (a : ℝ) (hu : ∀ x, u x = a)
    (hu1 : ∑ x, u x = 1) :
    ∃ v ∈ axisAmbientValues (L+1) k u,
      v ≤ Real.log ((tensorFrequencyTests (L+1) k).card : ℝ) := by
  classical
  rw [axis_uniform_value_sets L k hk u a hu hu1]
  have h₂ (x : SecretAt (L+1)) : x + x = 0 := by
    rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 by decide, zero_smul]
  have hB : (1 : AddChar (SecretAt (L+1)) ℂ) ∈ tensorFrequencyTests (L+1) k := by
    rw [← axis_frequency_zero (L+1), tensor_axis_frequency_mem_tests]
    exact tensor_rank_ball_zero (L+1) k
  obtain ⟨q,hq,hq1,hm,_,hb⟩ := shadow_caratheodory_entropy h₂ _ hB
  refine ⟨entropy q,⟨q,hq,hq1,?_,rfl⟩,hb⟩
  intro f hf hn
  refine hm _ ((tensor_axis_frequency_mem_tests (L+1) k f).mpr hf) ?_
  intro he
  exact hn (axis_frequency_injective (L+1) (he.trans (axis_frequency_zero (L+1)).symm))

end Nightfall.GEv6.TensorAxis
