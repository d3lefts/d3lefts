import GETensorAxisFourier
import GEShadowSaturation

/-! The actual tensor-basis pairing enumerates all characters. The
abstract Fourier saturation result therefore applies at every depth. -/
namespace Nightfall.GEv6.TensorAxis
open Finset
open Nightfall.StructuralInformation.T2UniformParseval

private abbrev Secret (L : ℕ) := BasisSites L → ZMod 2

theorem axis_frequency_injective (L : ℕ) : Function.Injective (axisFrequency L) := by
  classical
  intro f g h
  funext j
  let q : Secret L := fun k => if k = j then 1 else 0
  have e := congrArg (fun c : AddChar (Secret L) ℂ => c q) h
  change CharacterMarginals.sgn (∑ k, q k * f k) =
    CharacterMarginals.sgn (∑ k, q k * g k) at e
  have e' := CharacterMarginals.sgn_inj e
  have htest (r : Secret L) : (∑ k, q k * r k) = r j := by
    rw [Finset.sum_eq_single j]
    · simp [q]
    · intro k _ hk
      simp [q,hk]
    · simp
  rwa [htest f, htest g] at e'

theorem axis_frequency_surjective (L : ℕ) : Function.Surjective (axisFrequency L) := by
  classical
  by_contra hn
  have hl := Fintype.card_lt_of_injective_not_surjective _ (axis_frequency_injective L) hn
  rw [AddChar.card_eq] at hl
  exact (Nat.lt_irrefl _) hl

noncomputable def tensorFrequencyTests (L k : ℕ) : Finset (AddChar (Secret L) ℂ) := by
  classical
  exact (Finset.univ.filter (InTensorRankBall L k)).image (axisFrequency L)

theorem tensor_axis_frequency_mem_tests (L k : ℕ) (f : Secret L) :
    axisFrequency L f ∈ tensorFrequencyTests L k ↔ InTensorRankBall L k f := by
  classical
  unfold tensorFrequencyTests
  constructor
  · intro h
    obtain ⟨g,hg,e⟩ := Finset.mem_image.mp h
    have e' := axis_frequency_injective L e
    subst g
    exact (Finset.mem_filter.mp hg).2
  · intro h
    exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

private theorem tensor_rank_zero (L k : ℕ) : InTensorRankBall L k (0 : Secret L) :=
  ⟨[],by simp,by simp,rfl⟩

theorem axis_uniform_secret_walsh_zero (L : ℕ) (p : Secret L → ℝ) (a : ℝ)
    (hp : ∀ x, p x = a) (f : Secret L) (hf : f ≠ 0) :
    walshReal p (axisFrequency L f) = 0 := by
  classical
  have h₂ (x : Secret L) : x+x=0 := by
    rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 by decide, zero_smul]
  have hc : axisFrequency L f ≠ 1 := by
    intro h
    exact hf (axis_frequency_injective L (h.trans (axis_frequency_zero L).symm))
  unfold walshReal
  simp_rw [hp]
  rw [← Finset.mul_sum, shadow_nontrivial_sign_sum_zero h₂ _ hc, mul_zero]

/-- The full hidden entropy is forced precisely when the rank ball is
the entire task space; otherwise the missing-character law saves one bit. -/
theorem tensor_hidden_saturation_iff_rank_ball_full (L k : ℕ) :
    (∀ p : Secret L → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x = 1) →
      (∀ f : Secret L, InTensorRankBall L k f → f ≠ 0 →
        walshReal p (axisFrequency L f) = 0) →
      entropy p = Real.log (Fintype.card (Secret L) : ℝ)) ↔
    (∀ f : Secret L, InTensorRankBall L k f) := by
  classical
  have h₂ (x : Secret L) : x+x=0 := by
    rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 by decide, zero_smul]
  have hB : (1 : AddChar (Secret L) ℂ) ∈ tensorFrequencyTests L k := by
    rw [← axis_frequency_zero L, tensor_axis_frequency_mem_tests]
    exact tensor_rank_zero L k
  have h := shadow_saturation_iff_full_test h₂ (tensorFrequencyTests L k) hB
  have hM (p : Secret L → ℝ) :
      (∀ f : Secret L, InTensorRankBall L k f → f ≠ 0 → walshReal p (axisFrequency L f) = 0)
        ↔ (∀ s ∈ tensorFrequencyTests L k, s ≠ 1 → walshReal p s = 0) := by
    constructor
    · intro hf s hs hn
      obtain ⟨f,rfl⟩ := axis_frequency_surjective L s
      exact hf f ((tensor_axis_frequency_mem_tests L k f).mp hs)
        (fun e => hn (e ▸ axis_frequency_zero L))
    · intro hs f hf h0
      exact hs _ ((tensor_axis_frequency_mem_tests L k f).mpr hf)
        (fun e => h0 (axis_frequency_injective L (e.trans (axis_frequency_zero L).symm)))
  simp_rw [hM]
  rw [h]
  constructor
  · intro he f
    exact (tensor_axis_frequency_mem_tests L k f).mp (by rw [he]; exact Finset.mem_univ _)
  · intro hf
    apply Finset.eq_univ_of_forall
    intro s
    obtain ⟨f,rfl⟩ := axis_frequency_surjective L s
    exact (tensor_axis_frequency_mem_tests L k f).mpr (hf f)

end Nightfall.GEv6.TensorAxis
