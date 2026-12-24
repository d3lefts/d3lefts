import RCModels
import RCGentleDefs
import RCTorDefs
import Nightfall.RCPP.Realization

/-! # Certified statements, second list

Propositions 6.4 (robust form) and 6.5, the point-mass form of Corollary 4.3(c) and the dimension
formula of Theorem 6.2. `RCR4Main.lean` proves each of them. -/

open scoped TensorProduct
open Matrix

set_option linter.deprecated false

namespace Nightfall.RealCond

/-- **6.4, robust form.** Let `P` be an orthogonal projector and `ρ = PρP`, `σ` density matrices
with trace distance at most `ε < 1`. Then `Tr((1-P)σ) ≤ ε`, `Tr(Pσ) > 0`, and
`T(σ, PσP / Tr(Pσ)) ≤ √ε`. -/
def claimGentle : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (P ρ σ : Matrix n n ℂ), Pᴴ = P → P * P = P →
    IsDensity ρ → IsDensity σ → ρ = P * ρ * P → ∀ ε : ℝ, traceDist ρ σ ≤ ε → ε < 1 →
      ((1 - P) * σ).trace.re ≤ ε ∧ 0 < (P * σ).trace.re ∧ traceDist σ (conditioned P σ) ≤ √ε

/-- **6.5.** For ideals `H, I, J` of a commutative ring `R`, the module
`((I + H) ∩ (J + H)) / ((I ∩ J) + H)` is isomorphic to the cokernel of
`Tor_1(R/I ⊕ R/J, R/H) → Tor_1(R/(I + J), R/H)`. -/
def claimTor : Prop :=
  ∀ (R : Type) [CommRing R] (H I J : Ideal R),
    Nonempty ((↥((I ⊔ H) ⊓ (J ⊔ H)) ⧸ ((I ⊓ J) ⊔ H).submoduleOf ((I ⊔ H) ⊓ (J ⊔ H))) ≃ₗ[R]
      (Tor1 R (R ⧸ (I ⊔ J)) (R ⧸ H) ⧸ LinearMap.range (tor1Map (idealDiff I J) (R ⧸ H))))

/-- **4.3(c).** For `1 ≤ r ≤ d_rel`, a probability law on `D` and one on `Z'_r` with the same
second moment are both the point mass at `0`: every point of positive weight is `0`. -/
def claimPointMass : Prop :=
  ∀ (σ ι : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (Φ : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (W : Submodule ℝ (σ → ℝ)) (r : ℕ), 1 ≤ r → r ≤ dRel Φ W →
    ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (p : κ → ℝ) (x : κ → QuotSpace Φ W) (q : κ' → ℝ)
      (z : κ' → QuotSpace Φ W), (∀ j, 0 ≤ p j) → ∑ j, p j = 1 → (∀ j, x j ∈ codeQuot Φ W) →
      (∀ l, 0 ≤ q l) → ∑ l, q l = 1 → (∀ l, z l ∈ localSet ℝ (siteVec Φ W) r) →
      ∑ j, p j • tpow ℝ 2 (x j) = ∑ l, q l • tpow ℝ 2 (z l) →
      (∀ j, 0 < p j → x j = 0) ∧ ∀ l, 0 < q l → z l = 0

/-- **6.2, dimension formula.** For finite `A, B` the obstruction
`(span φ(A) ∩ span φ(B)) / span φ(A ∩ B)` has dimension
`rk φ(A) + rk φ(B) - rk φ(A ∪ B) - rk φ(A ∩ B)`. -/
def claimObstructionDimension : Prop :=
  ∀ (K X V : Type) [Field K] [AddCommGroup V] [Module K V] (φ : X → V) (A B : Set X),
    A.Finite → B.Finite →
    Module.finrank K (↥(RCPP.Lin (K := K) φ A ⊓ RCPP.Lin φ B) ⧸
        (RCPP.Lin (K := K) φ (A ∩ B)).comap (RCPP.Lin (K := K) φ A ⊓ RCPP.Lin φ B).subtype) +
      Module.finrank K (RCPP.Lin (K := K) φ (A ∪ B)) +
      Module.finrank K (RCPP.Lin (K := K) φ (A ∩ B)) =
    Module.finrank K (RCPP.Lin (K := K) φ A) + Module.finrank K (RCPP.Lin (K := K) φ B)

end Nightfall.RealCond
