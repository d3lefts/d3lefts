import VolumeII.Control
import Mathlib.Analysis.InnerProductSpace.Basic
/-! Chapter 13. A quotient forced by route equality and a worst-error test. -/
namespace VolumeII.Interface
open Relation
variable {X A : Type}
def Propagated (s : A → X → X) (r : X → X → Prop) (x y : X) :=
  ∃ a b w, r a b ∧ Control.run s id a w = x ∧ Control.run s id b w = y

theorem append (s : A → X → X) (a : X) (w : List A) (t : A) :
    Control.run s id a (w ++ [t]) = s t (Control.run s id a w) := by
  induction w generalizing a with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem quotient (s : A → X → X) (r : X → X → Prop) :
    IsLeast {p : X → X → Prop | Equivalence p ∧ r ≤ p ∧
       ∀ t x y, p x y → p (s t x) (s t y)} (EqvGen (Propagated s r)) := by
  constructor
  · refine ⟨EqvGen.is_equivalence _,fun a b h => .rel _ _ ⟨a,b,[],h,rfl,rfl⟩,?_⟩
    intro t x y h
    induction h with
    | rel x y h =>
      obtain ⟨a,b,w,e,rfl,rfl⟩ := h
      exact .rel _ _ ⟨a,b,w++[t],e,append ..,append ..⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  · rintro p ⟨e,b,c⟩ x y h
    induction h with
    | rel x y h =>
      obtain ⟨a,d,w,g,rfl,rfl⟩ := h
      have extend : ∀ a d, p a d → p (Control.run s id a w) (Control.run s id d w) := by
        induction w with
        | nil => exact fun _ _ h => h
        | cons t w ih => exact fun a d l => ih _ _ (c t _ _ l)
      exact extend a d (b _ _ g)
    | refl => exact e.refl _
    | symm _ _ _ ih => exact e.symm ih
    | trans _ _ _ _ _ i j => exact e.trans i j

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Projection specified by its two defining properties. The residual is observable,
and multiples of the kernel projection have the zero observation. -/
theorem minimax (D : E → Y) (target : E → ℝ) (u : E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (kernel : ∀ t : ℝ, D (t • u) = D 0)
    (residual : Determines D (fun x => target x - inner ℝ u x)) :
    IsLeast {r : ℝ | ∃ f : Y → ℝ, ∀ x : E, ‖x‖ ≤ ρ → |target x - f (D x)| ≤ r} (ρ * ‖u‖) := by
  obtain ⟨f,hf⟩ := (decoder_iff ..).mpr residual
  constructor
  · refine ⟨f,fun x hx => ?_⟩
    rw [hf,sub_sub_cancel,mul_comm]
    exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  · rintro r ⟨g,hg⟩
    by_cases n : ‖u‖ = 0
    · rw [n,mul_zero]
      exact (abs_nonneg _).trans (hg 0 (by simpa))
    let a := ρ / ‖u‖
    have ap : 0 ≤ a := div_nonneg hρ (norm_nonneg _)
    have q : a*‖u‖ = ρ := div_mul_cancel₀ _ n
    have x := hg (a • u) (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ap,q])
    have y := hg ((-a) • u) (by rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ap,q])
    rw [kernel] at x y
    have d := residual _ _ ((kernel a).trans (kernel (-a)).symm)
    dsimp only at d
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at d
    linarith [(abs_le.mp x).2,(abs_le.mp y).1,congrArg (· * ‖u‖) q]
end VolumeII.Interface
