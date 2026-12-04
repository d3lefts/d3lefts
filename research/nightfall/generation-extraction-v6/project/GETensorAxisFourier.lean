import GETensorRankBall
import GEGeneralMarginalFourier
import GECharacterMarginals

/-! Transport the general character-readout equivalence to the original
scalar-coordinate law of the recursive tensor code (§11.1). -/
namespace Nightfall.GEv6
open Finset
open Nightfall.StructuralInformation.T2UniformParseval

theorem finite_entropy_push_compose {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
    (f : A → B) (g : B → C) (p : A → ℝ) :
    finiteEntropyPush g (finiteEntropyPush f p) = finiteEntropyPush (g ∘ f) p := by
  classical
  funext z
  let φ : B → ℝ := fun y => if g y = z then 1 else 0
  calc
    _ = ∑ y, finiteEntropyPush f p y * φ y := by
      unfold finiteEntropyPush
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : g y = z <;> simp [φ,h]
    _ = ∑ x, p x * φ (f x) := finite_entropy_push_expectation f p φ
    _ = _ := by
      unfold finiteEntropyPush
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : g (f x) = z <;> simp [φ,h]

namespace TensorAxis

private abbrev Assignment (L : ℕ) := BasisSites L → ZMod 2

private def pairing (L : ℕ) (q f : Assignment L) : ZMod 2 := ∑ y, q y * f y

noncomputable def axisFrequency (L : ℕ) (f : Assignment L) : AddChar (Assignment L) ℂ where
  toFun q := CharacterMarginals.sgn (pairing L q f)
  map_zero_eq_one' := by simp [pairing,CharacterMarginals.sgn]
  map_add_eq_mul' q p := by
    change CharacterMarginals.sgn (pairing L (q+p) f) =
      CharacterMarginals.sgn (pairing L q f) * CharacterMarginals.sgn (pairing L p f)
    rw [← CharacterMarginals.sgn_add]
    congr 1
    simp only [pairing, Pi.add_apply, add_mul, sum_add_distrib]

theorem axis_frequency_add (L : ℕ) (f g : Assignment L) :
    axisFrequency L (f+g) = axisFrequency L f * axisFrequency L g := by
  ext q
  change CharacterMarginals.sgn (pairing L q (f+g)) =
    CharacterMarginals.sgn (pairing L q f) * CharacterMarginals.sgn (pairing L q g)
  rw [← CharacterMarginals.sgn_add]
  congr 1
  simp only [pairing, Pi.add_apply, mul_add, sum_add_distrib]

theorem axis_frequency_zero (L : ℕ) :
    axisFrequency L 0 = 1 := by
  ext q
  change CharacterMarginals.sgn (pairing L q 0) = (1 : AddChar (Assignment L) ℂ) q
  simp [pairing, CharacterMarginals.sgn]

theorem row_product_is_axis_frequency (L : ℕ) (is : List (Sites L)) :
    characterRowProduct (fun x => axisFrequency L (tensorCoefficient L x)) is =
      axisFrequency L (rowSum L is) := by
  induction is with
  | nil => exact (axis_frequency_zero L).symm
  | cons i is ih =>
    change axisFrequency L (tensorCoefficient L i) *
      characterRowProduct (fun x => axisFrequency L (tensorCoefficient L x)) is =
        axisFrequency L (tensorCoefficient L i + rowSum L is)
    rw [ih, axis_frequency_add]

def ambientAxisReadout (L : ℕ) (is : List (Sites L)) (w : Sites L → ZMod 2) :
    Fin is.length → Bool :=
  fun i => if w is[i] = 0 then false else true

theorem tensor_character_readout_is_original (L : ℕ) (is : List (Sites L)) (q : Assignment L) :
    characterReadout (fun x => axisFrequency L (tensorCoefficient L x)) is q =
      ambientAxisReadout L is (evaluate L q) := by
  funext i
  have hpair : evaluate L q is[i] = pairing L q (tensorCoefficient L is[i]) :=
    tensor_evaluate_is_pairing L q is[i]
  change characterReadoutBit (axisFrequency L (tensorCoefficient L is[i])) q =
    (if evaluate L q is[i] = 0 then false else true)
  rw [hpair]
  unfold characterReadoutBit sign
  change (if (CharacterMarginals.sgn (pairing L q (tensorCoefficient L is[i]))).re = -1
    then true else false) = (if pairing L q (tensorCoefficient L is[i]) = 0 then false else true)
  have e (u : ZMod 2) :
      (if (CharacterMarginals.sgn u).re = -1 then true else false) =
        (if u = 0 then false else true) := by
    by_cases hz : u = 0 <;> norm_num [CharacterMarginals.sgn,hz]
  exact e (pairing L q (tensorCoefficient L is[i]))

/-- For any two laws on the known all-depth code, every original
scalar-site marginal of order at most k agrees iff every moment on the
binary tensor rank ball agrees. Readout bits are a bijective encoding of ZMod 2. -/
theorem tensor_axis_marginal_match_iff_rank_ball_moments (L k : ℕ)
    (p q : Assignment L → ℝ) :
    (∀ is : List (Sites L), is.length ≤ k →
      finiteEntropyPush (ambientAxisReadout L is) (finiteEntropyPush (evaluate L) p) =
        finiteEntropyPush (ambientAxisReadout L is) (finiteEntropyPush (evaluate L) q)) ↔
    (∀ f : Assignment L, InTensorRankBall L k f →
      walshReal p (axisFrequency L f) = walshReal q (axisFrequency L f)) := by
  have h₂ (x : Assignment L) : x+x=0 := by
    rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 by decide, zero_smul]
  have hpush (is : List (Sites L)) (r : Assignment L → ℝ) :
      finiteEntropyPush (ambientAxisReadout L is) (finiteEntropyPush (evaluate L) r) =
        finiteEntropyPush (characterReadout (fun x => axisFrequency L (tensorCoefficient L x)) is) r := by
    rw [finite_entropy_push_compose]
    congr 1
    funext x
    exact (tensor_character_readout_is_original L is x).symm
  simp_rw [hpush]
  rw [character_readout_match_iff_moments h₂]
  simp_rw [row_product_is_axis_frequency]
  constructor
  · intro h f hf
    obtain ⟨is,hi,rfl⟩ := (tensor_rank_ball_iff_short_row_sum L k f).mp hf
    exact h is hi
  · intro h is hi
    exact h (rowSum L is) ((tensor_rank_ball_iff_short_row_sum L k _).mpr ⟨is,hi,rfl⟩)

end TensorAxis
end Nightfall.GEv6
