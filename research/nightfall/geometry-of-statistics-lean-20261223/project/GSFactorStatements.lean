import GSClassicalStatements

/-! # The factor in classical stability: definitions and frozen propositions

Proposition 13.3 bounds the distance of a law from the uniform law on the code by a constant
times the largest distance of its marginals on at most `k` sites. These propositions bound
every such constant from below, so its growth with the dimension is needed. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

section Defs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `T_k`: the largest total variation distance of the marginals on at most `k` sites. -/
noncomputable def lawLocalDist (k : ℕ) (p q : Word ι → ℝ) : ℝ :=
  sSup {t | ∃ A : Finset ι, A.card ≤ k ∧ t = tv (lawMarginal A p) (lawMarginal A q)}

/-- `c` is a stability constant at order `k`: `TV(p, π_C) ≤ c T_k` for every law `p`. -/
def StabilityConstant (C : Code ι) (k : ℕ) (c : ℝ) : Prop :=
  ∀ p : Word ι → ℝ, IsLaw p → tv p (uniformLaw C) ≤ c * lawLocalDist k p (uniformLaw C)

end Defs

/-- The sites of the simplex code of dimension `r`: the nonzero vectors of length `r`. -/
abbrev SimplexSite (r : ℕ) := {u : Word (Fin r) // u ≠ 0}

/-- The word `(j, u) ↦ u · yⱼ`. -/
def simplexMap (m r : ℕ) :
    (Fin m → Word (Fin r)) →ₗ[ZMod 2] Word (Fin m × SimplexSite r) where
  toFun y p := ∑ i, p.2.1 i * y p.1 i
  map_add' a b := by
    funext p
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t a := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The direct sum of `m` copies of the simplex code `[2^r - 1, r]`. -/
def simplexSum (m r : ℕ) : Code (Fin m × SimplexSite r) := LinearMap.range (simplexMap m r)

/-- For every code of even dimension and every `k` there is a law on the code that is far from
uniform although its small marginals are close. -/
def claimFactorLaw : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), Even (Module.finrank (ZMod 2) C) →
    ∀ k : ℕ, ∃ p : Word ι → ℝ, IsLaw p ∧ (∀ x, x ∉ C → p x = 0) ∧
      tv p (uniformLaw C) = (1 - ((2 : ℝ) ^ Module.finrank (ZMod 2) C)⁻¹) / 4 ∧
      (1 - ((2 : ℝ) ^ Module.finrank (ZMod 2) C)⁻¹) *
          Real.sqrt (2 ^ Module.finrank (ZMod 2) C) * lawLocalDist k p (uniformLaw C) ≤
        Real.sqrt (2 ^ k - 1) * tv p (uniformLaw C)

/-- Every stability constant is at least `(1 - 2^(-r)) 2^(r/2) (2^k - 1)^(-1/2)`. -/
def claimFactorNeeded : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ →
    Even (Module.finrank (ZMod 2) C) → ∀ k : ℕ, 1 ≤ k → ∀ c : ℝ, StabilityConstant C k c →
      (1 - ((2 : ℝ) ^ Module.finrank (ZMod 2) C)⁻¹) *
        Real.sqrt (2 ^ Module.finrank (ZMod 2) C) / Real.sqrt (2 ^ k - 1) ≤ c

/-- (a) The simplex code `[2^r - 1, r]` has classical order 3, and there the constant grows
like `2^(r/2)`. -/
def claimFactorSimplex : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    Fintype.card (Fin 1 × SimplexSite r) = 2 ^ r - 1 ∧
    Module.finrank (ZMod 2) (simplexSum 1 r) = r ∧
    probOrder (simplexSum 1 r) = 3 ∧
    (Even r → ∀ c : ℝ, StabilityConstant (simplexSum 1 r) 3 c →
      (1 - ((2 : ℝ) ^ r)⁻¹) * Real.sqrt (2 ^ r) / Real.sqrt 7 ≤ c)

/-- (b) For `m` copies of the `[7,3,4]` simplex code the length is `n = 7m`, the classical
order is `m`, and there the constant is at least `(1 - 2^(-3m)) 2^(n/7)`. -/
def claimFactorCopies : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    Fintype.card (Fin m × SimplexSite 3) = 7 * m ∧
    Module.finrank (ZMod 2) (simplexSum m 3) = 3 * m ∧
    probOrder (simplexSum m 3) = m ∧
    (Even m → ∀ c : ℝ, StabilityConstant (simplexSum m 3) m c →
      (1 - ((2 : ℝ) ^ (3 * m))⁻¹) * 2 ^ m ≤ c)

end Nightfall.GeometryOfStatistics
