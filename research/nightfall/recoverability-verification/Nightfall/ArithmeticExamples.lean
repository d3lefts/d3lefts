import Nightfall.Endpoint
open Nightfall.Recoverability

namespace Nightfall.Recoverability

def gridObs (p : ℚ × ℚ) : ℚ × ℚ :=
  (p.1, (p.2-p.1^2)*(p.2-p.1^4)*(p.2+3))

def ternaryGrid (p : ℚ × ℚ) : Prop :=
  (p.1 = -1 ∨ p.1 = 0 ∨ p.1 = 1) ∧
  (p.2 = -1 ∨ p.2 = 0 ∨ p.2 = 1)

theorem gridObs_injOn : Set.InjOn gridObs {p | ternaryGrid p} := by
  rintro ⟨x,y⟩ hx ⟨x',y'⟩ hx' he
  have h1 : x=x' := congrArg Prod.fst he
  subst x'
  have h2 : (y-x^2)*(y-x^4)*(y+3) =
      (y'-x^2)*(y'-x^4)*(y'+3) := congrArg Prod.snd he
  change ternaryGrid (x,y) at hx
  change ternaryGrid (x,y') at hx'
  obtain ⟨hx,hy⟩ := hx
  obtain ⟨_,hy'⟩ := hx'
  simp only [Prod.mk.injEq,true_and]
  rcases hx with rfl|rfl|rfl <;>
    rcases hy with rfl|rfl|rfl <;>
    rcases hy' with rfl|rfl|rfl <;> (norm_num at h2 <;> norm_num)

theorem gridObs_torus (t : ℚ) :
    gridObs (t,t^2) = gridObs (t,t^4) := by
  simp [gridObs]

theorem gridObs_persistent :
    ∀ n : ℕ, 0 < n → ¬ Function.Injective
      (fun p : ℚ × ℚ => gridObs (p.1^n,p.2^n)) := by
  intro n hn h
  have he : gridObs ((2:ℚ)^n,(4:ℚ)^n) =
      gridObs ((2:ℚ)^n,(16:ℚ)^n) := by
    have h4 : ((2:ℚ)^n)^2 = (4:ℚ)^n := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul]; norm_num
    have h16 : ((2:ℚ)^n)^4 = (16:ℚ)^n := by
      rw [← pow_mul, Nat.mul_comm n 4, pow_mul]; norm_num
    simpa only [h4,h16] using gridObs_torus ((2:ℚ)^n)
  have hf := h (a₁ := ((2:ℚ),4)) (a₂ := ((2:ℚ),16)) he
  exact (by norm_num : ¬ ((2:ℚ),(4:ℚ)) = ((2:ℚ),(16:ℚ))) hf

def uniObs (x : ℚ) : ℚ := x^2+3*x

theorem uniObs_ternary : Set.InjOn uniObs {x | x = -1 ∨ x = 0 ∨ x = 1} := by
  intro x hx y hy he
  change x = -1 ∨ x = 0 ∨ x = 1 at hx
  change y = -1 ∨ y = 0 ∨ y = 1 at hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    (norm_num [uniObs] at he <;> norm_num)

theorem uniObs_not_injective : ¬ Function.Injective uniObs := by
  intro h
  have he : uniObs 0 = uniObs (-3) := by norm_num [uniObs]
  exact (by norm_num : (0:ℚ) ≠ -3) (h he)

end Nightfall.Recoverability
