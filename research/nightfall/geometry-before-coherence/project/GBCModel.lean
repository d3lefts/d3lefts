import GBCFiniteCore

namespace Nightfall.GBC

abbrev Site (L : ℕ) := Fin L → Fin 3
abbrev SecretIndex (L : ℕ) := Fin L → Fin 2
abbrev Secret (L : ℕ) := SecretIndex L → ZMod 2

def rowEntry (L : ℕ) (s : Site L) (b : SecretIndex L) : ZMod 2 :=
  ∏ j : Fin L, if (s j).val = 2 ∨ (s j).val = (b j).val then 1 else 0

def evaluate (L : ℕ) (a : Secret L) : Word (Site L) :=
  fun s => ∑ b : SecretIndex L, a b * rowEntry L s b

def code (L : ℕ) : Set (Word (Site L)) := Set.range (evaluate L)

noncomputable def codeFinset (L : ℕ) : Finset (Word (Site L)) := by
  classical
  exact Finset.univ.image (evaluate L)

noncomputable def amplitude (L : ℕ) (θ : Word (Site L) → ℝ)
    (x : Word (Site L)) : ℂ := by
  classical
  exact if x ∈ code L then
    ((Real.sqrt (2 ^ (2 ^ L) : ℝ)) : ℂ)⁻¹ * Complex.exp (Complex.I * (θ x : ℂ))
    else 0

noncomputable def pureState (L : ℕ) (θ : Word (Site L) → ℝ) : Op (Site L) :=
  fun x y => amplitude L θ x * star (amplitude L θ y)

noncomputable def omega (L : ℕ) (θ : Word (Site L) → ℝ) (damp : ℝ) : Op (Site L) :=
  dephase (damp : ℂ) (pureState L θ)

noncomputable def psd {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Op ι) : Prop := by
  classical
  exact (∀ x y, M x y = star (M y x)) ∧
    ∀ v : Word ι → ℂ,
      0 ≤ (∑ x : Word ι, ∑ y : Word ι, star (v x) * M x y * v y).re

noncomputable def density {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Op ι) : Prop := by
  classical
  exact psd M ∧ (∑ x : Word ι, M x x) = 1

def marginalAgreement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (M N : Op ι) : Prop :=
  ∀ A : Finset ι, A.card ≤ k → marginal A M = marginal A N

def UDA {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (M : Op ι) : Prop :=
  density M ∧ ∀ N : Op ι, density N → marginalAgreement k M N → N = M

def sharpUDA {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (M : Op ι) : Prop := UDA k M ∧ ∀ j < k, ¬ UDA j M

def positiveOnCode (L : ℕ) (M : Op (Site L)) : Prop :=
  density M ∧ codeSupported (code L) M ∧
  ∀ v : Word (Site L) → ℂ, v ≠ 0 →
    (∀ x ∉ code L, v x = 0) →
    0 < (∑ x : Word (Site L), ∑ y : Word (Site L), star (v x) * M x y * v y).re

def claimPureUDA : Prop := ∀ L : ℕ, 2 ≤ L →
  ∀ θ : Word (Site L) → ℝ, sharpUDA (2 ^ L) (pureState L θ)

def claimMixedUDA : Prop := ∀ L : ℕ, 2 ≤ L →
  (∀ M : Op (Site L), density M → codeSupported (code L) M → UDA (2 * 3 ^ (L-1)) M) ∧
  (∀ M : Op (Site L), positiveOnCode L M → sharpUDA (2 * 3 ^ (L-1)) M)

def claimDephasingUDA : Prop := ∀ L : ℕ, 2 ≤ L →
  ∀ (θ : Word (Site L) → ℝ) (damp : ℝ), 0 ≤ damp → damp ≤ 1 →
    sharpUDA (if damp = 1 then 2 ^ L else 2 * 3 ^ (L-1)) (omega L θ damp)

noncomputable def siteHamming {L : ℕ} (s t : Site L) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Fin L => s j ≠ t j)).card

def adjacent {L : ℕ} (p : Equiv.Perm (Site L)) (s t : Site L) : Prop :=
  siteHamming (p s) (p t) = 1

noncomputable def diagonalMarginal (L : ℕ) (p : Equiv.Perm (Site L))
    (A : Finset (Site L)) (z : Word A) : ℝ := by
  classical
  exact (((codeFinset L).filter (fun c =>
    restrictWord A (fun s => c (p s)) = z)).card : ℝ) / (codeFinset L).card

def geometryDetermines (L k : ℕ) : Prop :=
  ∀ p q : Equiv.Perm (Site L),
    (∀ A : Finset (Site L), A.card ≤ k → ∀ z : Word A,
      diagonalMarginal L p A z = diagonalMarginal L q A z) →
    ∀ s t : Site L, adjacent p s t ↔ adjacent q s t

def claimGeometryOrder : Prop := ∀ L : ℕ, 2 ≤ L →
  geometryDetermines L 3 ∧ ∀ k < 3, ¬ geometryDetermines L k

def claimCodeCard : Prop := ∀ L : ℕ, (codeFinset L).card = 2 ^ (2 ^ L)

def claimCodeMinDistance : Prop := ∀ L : ℕ,
  (∀ x ∈ code L, ∀ y ∈ code L, x ≠ y → 2 ^ L ≤ (diffSites x y).card) ∧
  (∃ x ∈ code L, ∃ y ∈ code L, x ≠ y ∧ (diffSites x y).card = 2 ^ L)

def claimIntersecting : Prop := ∀ L : ℕ, ∀ g ∈ code L, g ≠ 0 →
  Set.InjOn (restrictWord (diffSites g 0)) (code L)

def claimMaxWeight : Prop := ∀ L : ℕ, 1 ≤ L →
  (∀ g ∈ code L, (diffSites g 0).card ≤ 2 * 3 ^ (L-1)) ∧
  (∃ g ∈ code L, (diffSites g 0).card = 2 * 3 ^ (L-1))

end Nightfall.GBC
