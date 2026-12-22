import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.Set.Function

namespace Nightfall.Recoverability

universe u v w
variable {X : Type u} {Y : Type v} {D : Type w}

def Collision (O : X → Y) (x y : X) : Prop := O x = O y

def Recoverable (O : X → Y) (T : X → D) : Prop :=
  ∀ x y, O x = O y → T x = T y

/-- Recovery on the actual image, without requiring an inhabited target. -/
theorem recoverable_iff_factor (O : X → Y) (T : X → D) :
    Recoverable O T ↔ ∃ R : Set.range O → D,
      ∀ x, R ⟨O x, ⟨x, rfl⟩⟩ = T x := by
  classical
  constructor
  · intro h
    let R : Set.range O → D := fun y => T (Classical.choose y.property)
    refine ⟨R, ?_⟩
    intro x
    change T (Classical.choose (show O x ∈ Set.range O from ⟨x, rfl⟩)) = T x
    apply h
    exact Classical.choose_spec (show O x ∈ Set.range O from ⟨x, rfl⟩)
  · rintro ⟨R, hR⟩ x y h
    have e : (⟨O x, ⟨x, rfl⟩⟩ : Set.range O) = ⟨O y, ⟨y, rfl⟩⟩ := Subtype.ext h
    exact (hR x).symm.trans ((congrArg R e).trans (hR y))

theorem recoverable_id_iff_injective (O : X → Y) :
    Recoverable O (id : X → X) ↔ Function.Injective O := by
  rfl

theorem recoverable_postprocess {Z : Type*} (O : X → Y) (T : X → D)
    (f : D → Z) (h : Recoverable O T) : Recoverable O (f ∘ T) := by
  intro x y e
  exact congrArg f (h x y e)

theorem recoverable_refine {Z : Type*} (O : X → Y) (P : X → Z)
    (T : X → D) (h : Recoverable P O) (g : Recoverable O T) :
    Recoverable P T := by
  intro x y e
  exact g x y (h x y e)

/-- Any finite system of scalar polynomial equations can be represented by
    persistent noninjectivity of a scalar-multiplication observation family.
    The statement here is stronger at the function level: no polynomial hypothesis. -/
def scalarObservation {K : Type*} [Field K] {ι : Type*}
    (a : ι → K) (n : ℕ) (x : K) : ι → K := fun i => a i * x ^ n

theorem persistent_scalar_iff {K : Type*} [Field K] {ι : Type*} (a : ι → K) :
    (∀ n : ℕ, 0 < n → ¬ Function.Injective (scalarObservation a n)) ↔
      ∀ i, a i = 0 := by
  classical
  constructor
  · intro h i
    by_contra hi
    apply h 1 (by decide)
    intro x y e
    have he := congrFun e i
    simp only [scalarObservation, pow_one] at he
    exact mul_left_cancel₀ hi he
  · intro h n hn hinj
    have e : scalarObservation a n 0 = scalarObservation a n 1 := by
      funext i
      simp [scalarObservation, h i]
    exact zero_ne_one (hinj e)

end Nightfall.Recoverability
