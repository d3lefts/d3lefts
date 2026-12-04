import GESupportCoreHet
import GEInfoTree
namespace Nightfall.GEv6.Het
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
  [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

/-- One fixed component map works at every transcript of a fixed generator.
The observation can encode the entire adaptive history and the next read may
be chosen after that history. The second equality also allows any residual statistic. -/
theorem supportH_posterior_split (nu : Omega A → ℝ) (x₀ : PosSupportH nu)
    (G : Generator (ProductAllowedH (A := A)) nu) {H Y : Type} [Fintype H]
    [DecidableEq H] [Fintype Y] [DecidableEq Y] :
    ∃ ct : Fin G.n → DLabelH nu, ∀ (history : Omega A → H) (h : H) (next : Omega A → Y),
      let w := childWeight history G.w G.Q h
      let q := childRow history G.Q h
      let r := observationRows next q
      (∀ t x, w t * q t x ≠ 0 → dLabelH nu x₀ x = ct t) ∧
      generatorInfo w r = generatorInfo (sliceMass ct w) (coarsenedRows ct w r) +
        ∑ k, sliceMass ct w k * generatorInfo (conditionalMass ct w k) r := by
  obtain ⟨ct,hct⟩ := productH_generator_determines_dLabelH nu x₀ G
  refine ⟨ct, ?_⟩
  intro history h next
  exact ⟨child_common_support history G.w G.Q _ ct hct h,
    finite_latent_info_chain ct _ _ (child_weight_nonnegative history G.w G.Q
      G.w_nonneg G.Q_nonneg h)⟩
end Nightfall.GEv6.Het
