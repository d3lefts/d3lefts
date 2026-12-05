import GEMixCoset
import GECharacterClassCount
import GEWeylRank

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery Nightfall.StructuralInformation.T2UniformParseval
open Classical
attribute [local instance] quotFintype
variable {W : Type} [Fintype W]

theorem actual_code_mix {n : ℕ} [Nonempty (Fin n)]
    (C : Submodule (ZMod 2) (LocalMove.Word n)) (pw : Fin n → ℝ) (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a, pw a = 1)
    (η : ℝ) (hη : 0 < η) :
    let ℓ := WeylRank.ell C
    ∃ S : Finset (Fin n), (∀ j ∈ S, 0 < pw j) ∧
      S.card ≤ Module.finrank (ZMod 2) C ∧
      (S.card : ℝ) ≤ entropy (pushV ℓ pw) / (2 * η * Real.log 2) ∧
      ∀ (Kh : Fin n → Fin n → ℂ), IsEffect Kh →
      ∀ (p : W → ℝ), (∀ w, 0 ≤ p w) → ∑ w, p w = 1 →
      ∀ (σ : W → Fin n → ℝ), (∀ w a, σ w a * σ w a = 1) →
        let B := Hm (fun z => ∑ x, nuX ℓ S p σ x z) / Real.log 2
        let k := kOf B η
        mse ℓ pw Kh p σ (estimator ℓ S pw Kh p σ k) ≤ 2 * η ∧
        2 * (k : ℝ) ≤ 4 * B / η + 2 ∧
        (∀ w s s' z', Xread ℓ S (σ w) s = Xread ℓ S (σ w) s' →
          (∀ a ∈ pathCoords k (nuX ℓ S p σ (Xread ℓ S (σ w) s)) (Zdec ℓ S (σ w)),
            Zdec ℓ S (σ w) a = z' a) →
          pathMaj k (nuX ℓ S p σ (Xread ℓ S (σ w) s)) (Zdec ℓ S (σ w)) =
            pathMaj k (nuX ℓ S p σ (Xread ℓ S (σ w) s')) z') ∧
        (∀ w s a, zr (Zdec ℓ S (σ w) a) = coord ℓ (σ w) s a * coord ℓ (σ w) s (repOf ℓ S a) *
            ∏ j ∈ decSet ℓ S a, coord ℓ (σ w) s j) ∧
        (∀ a, decSet ℓ S a ⊆ S) ∧
        (∀ w s, (S ∪ (pathCoords k (nuX ℓ S p σ (Xread ℓ S (σ w) s)) (Zdec ℓ S (σ w))).biUnion
            (fun a => {a, repOf ℓ S a})).card ≤ S.card + 2 * k) := by
  let ℓ := WeylRank.ell C
  obtain ⟨S,hp,hr,he,hs⟩ := thm_mix (W := W) ℓ pw hpw hpw1 η hη
  refine ⟨S,hp,?_,he,hs⟩
  have hd := Submodule.finrank_le (Submodule.span (ZMod 2) (Set.range ℓ))
  exact hr.trans (hd.trans_eq (CharacterClassCount.dual_dimension C))

end Nightfall.GEv6.Mix
