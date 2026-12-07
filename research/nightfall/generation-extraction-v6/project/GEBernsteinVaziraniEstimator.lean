import GEBernsteinVaziraniBent
import GERisk

namespace Nightfall.GEv6.OneQuery
open Finset Nightfall.GEv6 Nightfall.PaperVIIAffinePosterior
open Nightfall.StructuralInformation.T2UniformParseval
open Classical
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

theorem posterior_mse_below_any_constant
    (L : Submodule (ZMod 2) V) (f : AddChar V ℂ → ℝ) (s0 : AddChar V ℂ) (a : ℝ) :
    postVar L f s0 ≤
      (∑ t : AddChar (V ⧸ L) ℂ, (f (post L s0 t)-a)^2) / ((@Fintype.card (V ⧸ L) (quotFintype L)) : ℝ) := by
  letI := quotFintype L
  let p : AddChar (V ⧸ L) ℂ → ℝ := fun _ => 1
  let g : AddChar (V ⧸ L) ℂ → ℝ := fun t => f (post L s0 t)
  have hmass : mass p = ((@Fintype.card (V ⧸ L) (quotFintype L)) : ℝ) := card_addChar_quot L
  have hm : mean p g = postMean L f s0 := by
    unfold mean postMean
    rw [hmass]
    simp [p,g]
  have h := posterior_mean_optimal p g a (fun _ => by dsimp [p]; norm_num)
    (by rw [hmass]; positivity)
  rw [hm] at h
  unfold postVar
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [loss,p,g,one_mul] using h

theorem actual_bv_bent_estimator_floor (t : Tree (ZMod 2) V) (r m : ℕ)
    (hr : ∀ s, (trace t s).length ≤ r) (hm : r+2 ≤ m)
    (accepts : AddChar V ℂ → Bool) (c : V → ℝ)
    (hfourier : ∀ s, polynomial univ c s = 2 * (if accepts s then 1 else 0) - 1)
    (hB : ∀ v, |c v| ≤ 1 / (2 : ℝ)^m) (s : Secret (ZMod 2) V) (a : ℝ) :
    let M := compress walshTransition (acceptedWalshDiagonal accepts)
    (15/64:ℝ) ≤ (∑ z : AddChar (V ⧸ pathSpan t s) ℂ,
      (acceptance bvUniformWeight M (post (pathSpan t s) (binarySecretCharacter s) z)-a)^2) /
      ((@Fintype.card (V ⧸ pathSpan t s) (quotFintype (pathSpan t s))) : ℝ) := by
  intro M
  exact (actual_bv_bent_leaf_floor t r m hr hm accepts c hfourier hB s).2.trans
    (posterior_mse_below_any_constant _ _ _ a)

end
end Nightfall.GEv6.OneQuery
