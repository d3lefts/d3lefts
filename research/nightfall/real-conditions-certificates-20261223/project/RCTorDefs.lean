import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The map of Tor modules attached to two ideals -/

open CategoryTheory

namespace Nightfall.RealCond

variable {R : Type} [CommRing R]

/-- `R/I ⊕ R/J → R/(I + J)`, `(x, y) ↦ x - y`. -/
noncomputable def idealDiff (I J : Ideal R) : ((R ⧸ I) × (R ⧸ J)) →ₗ[R] R ⧸ (I ⊔ J) :=
  (Ideal.Quotient.factorₐ R (le_sup_left : I ≤ I ⊔ J)).toLinearMap.comp (LinearMap.fst R _ _) -
    (Ideal.Quotient.factorₐ R (le_sup_right : J ≤ I ⊔ J)).toLinearMap.comp (LinearMap.snd R _ _)

/-- `Tor_1(X, Y)` for `R`-modules, as defined in Mathlib. -/
noncomputable abbrev Tor1 (R : Type) [CommRing R] (X Y : Type) [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] : ModuleCat.{0} R :=
  ((Tor (ModuleCat.{0} R) 1).obj (ModuleCat.of R X)).obj (ModuleCat.of R Y)

/-- `Tor_1(g, Y)`. -/
noncomputable abbrev tor1Map {X X' : Type} [AddCommGroup X] [Module R X] [AddCommGroup X']
    [Module R X'] (g : X →ₗ[R] X') (Y : Type) [AddCommGroup Y] [Module R Y] :
    Tor1 R X Y →ₗ[R] Tor1 R X' Y :=
  (((Tor (ModuleCat.{0} R) 1).map (ModuleCat.ofHom g)).app (ModuleCat.of R Y)).hom

end Nightfall.RealCond
