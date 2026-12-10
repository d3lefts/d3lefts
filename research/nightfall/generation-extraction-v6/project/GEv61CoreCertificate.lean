import GESlowLeakRepresentationRule

namespace Nightfall.GEv6
open Finset Nightfall.ProductSpace.RowBound
noncomputable section

/-- Bundling the finite types makes the R1 child an actual certificate at a
different source, not an externally assumed upper bound. -/
structure GECoreSource where
  Coord : Type
  Value : Type
  [coordFinite : Fintype Coord]
  [coordEq : DecidableEq Coord]
  [valueFinite : Fintype Value]
  [valueEq : DecidableEq Value]
  [valueNonempty : Nonempty Value]

attribute [instance] GECoreSource.coordFinite GECoreSource.coordEq
  GECoreSource.valueFinite GECoreSource.valueEq GECoreSource.valueNonempty

abbrev GECoreSource.Point (s : GECoreSource) := s.Coord → s.Value

structure GECoreLaw (s : GECoreSource) where
  mass : s.Point → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

abbrev GECoreTolerance := {t : ℝ // 0 < t ∧ t ≤ 1}

def coreAnswerMass {s : GECoreSource} (p : GECoreLaw s) (j : s.Coord)
    (a : s.Value) : ℝ :=
  sliceMass (fun x : s.Point => x j) p.mass a

/-- The corrected v6.1 catalogue has precisely four constructors. The R0
charge takes the maximum only over positive-probability children. -/
inductive GECoreCertificate :
    (s : GECoreSource) → GECoreLaw s → ℕ → GECoreTolerance → ℕ → Prop
  | resolved {s : GECoreSource} (p : GECoreLaw s) (d : ℕ) (τ : GECoreTolerance) :
      (∀ f : s.Point → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → HasProdDegreeLE f d →
        loss p.mass f (mean p.mass f) ≤ τ.val) →
      GECoreCertificate s p d τ 0
  | wyner {s : GECoreSource} (p : GECoreLaw s) (d : ℕ) (τ : GECoreTolerance) :
      GECoreCertificate s p d τ (wynerLeafCharge p.mass d τ.val)
  | restrict {s : GECoreSource} (p : GECoreLaw s) (d : ℕ) (τ : GECoreTolerance)
      (j : s.Coord) (child : s.Value → GECoreLaw s)
      (δ : s.Value → GECoreTolerance) (q : s.Value → ℕ)
      (reached : Finset s.Value)
      (hReach : ∀ a, a ∈ reached ↔ 0 < coreAnswerMass p j a)
      (hChild : ∀ a ∈ reached, (child a).mass =
        conditionalMass (fun x : s.Point => x j) p.mass a)
      (hRisk : (∑ a, coreAnswerMass p j a * (δ a).val) ≤ τ.val) :
      (∀ a ∈ reached, GECoreCertificate s (child a) d (δ a) (q a)) →
      GECoreCertificate s p d τ (reached.sup q + 1)
  | representation {s t : GECoreSource} (p : GECoreLaw s) (ν : GECoreLaw t)
      (enc : t.Point → s.Point) (b r d q : ℕ) (τ : GECoreTolerance)
      (L : s.Coord → Finset t.Coord)
      (hL : ∀ i, (L i).card ≤ b)
      (hEnc : ∀ i, ∀ y y' : t.Point, (∀ j ∈ L i, y j = y' j) → enc y i = enc y' i)
      (hPush : ∀ x, p.mass x = sliceMass enc ν.mass x)
      (rec : t.Coord → RecoveryTree s.Coord s.Value t.Value)
      (hDepth : ∀ j, recoveryFits r (rec j))
      (hRecover : ∀ y, 0 < ν.mass y → ∀ j, recoveryEval (enc y) (rec j) = y j) :
      GECoreCertificate t ν (b*d) τ q →
      GECoreCertificate s p d τ (r*q)

theorem core_certificate_minimum (s : GECoreSource) (p : GECoreLaw s)
    (d : ℕ) (τ : GECoreTolerance) :
    ∃ k, IsLeast {q | GECoreCertificate s p d τ q} k ∧
      k ≤ wynerLeafCharge p.mass d τ.val := by
  let E : ∃ q, GECoreCertificate s p d τ q := ⟨_, .wyner p d τ⟩
  exact ⟨Nat.find E, ⟨Nat.find_spec E, fun _ h => Nat.find_min' E h⟩,
    Nat.find_min' E (.wyner p d τ)⟩

end
end Nightfall.GEv6
