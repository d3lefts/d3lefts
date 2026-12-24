import Mathlib

/-! Products of distinct coordinate forms. Definitions taken unchanged from the umbrella
package (`Nightfall/Flagship/PointThreshold.lean`, `Nightfall/PointCode.lean`). -/

open MvPolynomial Finset

namespace Nightfall.Flagship

variable {K : Type} [Field K] {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

/-- The ideal of the origin. -/
noncomputable def originIdeal (σ : Type) (K : Type) [Field K] : Ideal (MvPolynomial σ K) :=
  Ideal.span (Set.range fun k : σ => (X k : MvPolynomial σ K))

/-- The coordinate form `ℓ_i = ∑_j G_{j i} X_j`. -/
noncomputable def form (G : σ → ι → K) (i : ι) : MvPolynomial σ K := ∑ j, C (G j i) * X j

/-- The codeword of the message `x`. -/
def codeword (G : σ → ι → K) (x : σ → K) (i : ι) : K := ∑ j, G j i * x j

/-- Weight of the codeword of `x` on the coordinates `s`. -/
noncomputable def wt (G : σ → ι → K) (s : Finset ι) (x : σ → K) : ℕ := by
  classical exact (s.filter fun i => codeword G x i ≠ 0).card

/-- The ideal of `r`-fold products of distinct forms from `s`. -/
noncomputable def foldIdeal (G : σ → ι → K) (s : Finset ι) (r : ℕ) : Ideal (MvPolynomial σ K) :=
  Ideal.span ((fun T : Finset ι => ∏ i ∈ T, form G i) '' {T | T ⊆ s ∧ T.card = r})

end Nightfall.Flagship
