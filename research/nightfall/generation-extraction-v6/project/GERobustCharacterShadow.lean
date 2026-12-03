import GERobustProjection
import GERobustSignGram

/-! Character-level form of the robust known-support entropy bounds.
The clique uses actual character products. The restriction estimate
pulls task characters back along the restriction homomorphism. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.StructuralInformation.T2UniformParseval

section Character
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

private theorem binary_character_is_sign (h₂ : ∀ x : V, x+x=0)
    (s : AddChar V ℂ) (x : V) : s x = 1 ∨ s x = -1 := by
  have hs : s x * s x = 1 := by rw [← s.map_add_eq_mul, h₂, s.map_zero_eq_one]
  have hf : (s x - 1) * (s x + 1) = 0 := by
    calc
      _ = s x * s x - 1 := by ring
      _ = 0 := by rw [hs, sub_self]
  rcases mul_eq_zero.mp hf with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    linear_combination h

theorem binary_character_sign_product (h₂ : ∀ x : V, x+x=0)
    (s t : AddChar V ℂ) (x : V) :
    sign (s*t) x = sign s x * sign t x := by
  unfold sign
  rw [AddChar.mul_apply]
  rcases binary_character_is_sign h₂ s x with h | h <;>
    rcases binary_character_is_sign h₂ t x with k | k <;> simp [h, k]

theorem binary_character_product_ne_one (h₂ : ∀ x : V, x+x=0)
    (s t : AddChar V ℂ) (hst : s ≠ t) : s*t ≠ 1 := by
  have hs : s*s = 1 := by
    ext x
    rw [AddChar.mul_apply, ← s.map_add_eq_mul, h₂] <;> simp
  intro h
  apply hst
  calc
    s = s * 1 := (mul_one s).symm
    _ = s * (s*t) := congrArg (fun c : AddChar V ℂ => s * c) h.symm
    _ = t := by rw [← mul_assoc, hs, one_mul]

theorem robust_binary_walsh_clique_entropy (h₂ : ∀ x : V, x+x=0)
    (p : V → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (B S : Finset (AddChar V ℂ)) (hS : S.Nonempty)
    (hclique : ∀ s ∈ S, ∀ t ∈ S, s*t ∈ B)
    (eta : ℝ) (hη : 0 ≤ eta)
    (hmom : ∀ s ∈ B, s ≠ 1 → |walshReal p s| ≤ eta) :
    Real.log (S.card : ℝ) - Real.log (1 + ((S.card : ℝ)-1)*eta) ≤ entropy p := by
  classical
  have hsign (s : AddChar V ℂ) (x : V) : |sign s x| = 1 := by
    rcases binary_character_is_sign h₂ s x with h | h <;> simp [sign, h]
  have hpair (s : AddChar V ℂ) (hs : s ∈ S)
      (t : AddChar V ℂ) (ht : t ∈ S) (hne : s ≠ t) :
      |∑ x, p x * (sign s x * sign t x)| ≤ eta := by
    simp_rw [← binary_character_sign_product h₂]
    exact hmom (s*t) (hclique s hs t ht) (binary_character_product_ne_one h₂ s t hne)
  exact robust_sign_gram_entropy S hS p hp h1 sign hsign eta hη hpair
end Character

section Restriction
variable {V G : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
  [AddCommGroup G] [Fintype G] [DecidableEq G]

def pullbackBinaryCharacter (r : V →+ G) (s : AddChar G ℂ) : AddChar V ℂ where
  toFun x := s (r x)
  map_zero_eq_one' := by rw [r.map_zero, s.map_zero_eq_one]
  map_add_eq_mul' x y := by rw [r.map_add, s.map_add_eq_mul]

theorem pullback_binary_character_injective (r : V →+ G)
    (hr : Function.Surjective r) :
    Function.Injective (pullbackBinaryCharacter r) := by
  intro s t h
  ext g
  obtain ⟨x, rfl⟩ := hr g
  exact congrArg (fun u : AddChar V ℂ => u x) h

theorem walsh_restriction_is_pullback (r : V →+ G) (p : V → ℝ) (s : AddChar G ℂ) :
    walshReal (finiteEntropyPush r p) s = walshReal p (pullbackBinaryCharacter r s) :=
  walsh_of_finite_entropy_push r p s

/-- The subspace dimension is expressed by a binary-coordinate
equivalence for the restricted group. All moments are tested on V. -/
theorem robust_binary_walsh_restriction_entropy (h₂ : ∀ x : G, x+x=0)
    (d : ℕ) (e : G ≃ (Fin d → ZMod 2))
    (r : V →+ G) (hr : Function.Surjective r)
    (p : V → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (B : Finset (AddChar V ℂ))
    (hB : ∀ s : AddChar G ℂ, s ≠ 1 → pullbackBinaryCharacter r s ∈ B)
    (eta : ℝ) (hη : 0 ≤ eta)
    (hmom : ∀ s ∈ B, s ≠ 1 → |walshReal p s| ≤ eta) :
    (d : ℝ) * Real.log 2 - Real.log (1 + ((2:ℝ)^d-1)*eta^2) ≤ entropy p := by
  have hcard : Fintype.card G = 2^d := by
    rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hz (x : G) : sign (1 : AddChar G ℂ) x = 1 := by simp [sign]
  have hpb : pullbackBinaryCharacter r (1 : AddChar G ℂ) = 1 := by
    ext x
    change (1 : AddChar G ℂ) (r x) = (1 : AddChar V ℂ) x
    simp
  have ht (s : AddChar G ℂ) (hs : s ≠ 1) :
      |walshReal (finiteEntropyPush r p) s| ≤ eta := by
    rw [walsh_restriction_is_pullback]
    refine hmom _ (hB s hs) ?_
    intro he
    exact hs (pullback_binary_character_injective r hr (he.trans hpb.symm))
  have h := robust_projected_walsh_entropy h₂ r p hp h1 1 hz eta hη ht
  rw [hcard] at h
  push_cast at h
  rw [Real.log_pow] at h
  exact h
end Restriction
end Nightfall.GEv6
