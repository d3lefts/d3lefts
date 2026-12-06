import GSPEntropyConverse

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation Nightfall.GSP.Fano

noncomputable section

/-- Actual average error, on the joint input-message distribution,
not an entropy ledger supplied as a hypothesis. -/
def codeError {Q M : Type} [Fintype Q] [Fintype M] [DecidableEq Q] {d : ℕ}
    (p : (Fin d → Q) × M → ℝ) (guess : M → Q) (i : Fin d) : ℝ :=
  1-∑ z, if z.1 i=guess z.2 then p z else 0

/-- A shared independent seed selects an arbitrary stochastic code
with fixed message alphabet. The source is uniform for every seed.
The conclusion is the per-coordinate Fano ledger, with all entropy
premises derived from the finite joint distributions. -/
def ClassicalSeededLedger44 : Prop :=
  ∀ (Q M R : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q]
    [Fintype M] [DecidableEq M] [Fintype R]
    (d : ℕ) (w : R → ℝ) (p : R → (Fin d → Q) × M → ℝ)
    (guess : R → Fin d → M → Q),
    (∀ r,0≤w r) → (∑ r,w r=1) →
    (∀ r z,0≤p r z) → (∀ r,∑ z,p r z=1) →
    (∀ r,sliceMass Prod.fst (p r)=uniform (Fin d→Q)) →
    let δ := fun i=>∑ r,w r*codeError (p r) (guess r i) i
    (∀ i,0≤δ i ∧ δ i≤1) ∧
    (d:ℝ)*Real.log (Fintype.card Q)-∑ i,fanoTerm (Fintype.card Q) (δ i) ≤
      Real.log (Fintype.card M)

end
end Nightfall.GSP.Manuscript
