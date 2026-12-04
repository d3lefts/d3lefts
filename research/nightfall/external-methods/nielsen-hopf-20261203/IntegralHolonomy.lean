import Mathlib

/-! Isolated integral holonomy certificate candidates. No manuscript imports.
The finite-group fiber equivalence is exact; analytic Hopf geometry, general
Smith reduction and Shannon entropy interpretation are separate endpoints. -/

namespace Nightfall.IntegralHolonomy

section Fiber
variable {G H J : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]

/-- Translate the kernel onto the actual observation fiber. -/
def fiberEquiv (f : G →+ H) (x : G) :
    {k : G // f k = 0} ≃ {y : G // f y = f x} where
  toFun k := ⟨x + k.val, by rw [map_add, k.property, add_zero]⟩
  invFun y := ⟨y.val - x, by rw [map_sub, y.property, sub_self]⟩
  left_inv k := by
    apply Subtype.ext
    change x + k.val - x = k.val
    abel
  right_inv y := by
    apply Subtype.ext
    change x + (y.val - x) = y.val
    abel

theorem fiber_card (f : G →+ H) (x : G) :
    Nat.card {y : G // f y = f x} = Nat.card {k : G // f k = 0} :=
  Nat.card_congr (fiberEquiv f x).symm

/-- Two observations agree precisely on kernel differences. -/
theorem same_obs_iff (f : G →+ H) (x y : G) :
    f y = f x ↔ f (y - x) = 0 := by
  rw [map_sub, sub_eq_zero]

/-- Target observations on a posterior fiber are a translated kernel image. -/
theorem target_fiber (f : G →+ H) (g : G →+ J) (x : G) (t : J) :
    (∃ y : G, f y = f x ∧ g y = t) ↔
    (∃ k : G, f k = 0 ∧ g x + g k = t) := by
  constructor
  · rintro ⟨y, hy, ht⟩
    refine ⟨y - x, ?_, ?_⟩
    · rw [map_sub, hy, sub_self]
    · rw [map_sub, ← ht]
      abel
  · rintro ⟨k, hk, ht⟩
    exact ⟨x + k, by rw [map_add, hk, add_zero], by rw [map_add, ht]⟩

/-- Rectangular completion for a pair of homomorphic views is equivalent
to reachability by their two kernels; this is the group common-part bridge. -/
theorem rectangle_iff (f : G →+ H) (g : G →+ J) (x y : G) :
    (∃ z : G, f z = f x ∧ g z = g y) ↔
    (∃ u v : G, f u = 0 ∧ g v = 0 ∧ y = x + u + v) := by
  constructor
  · rintro ⟨z, hz, hz'⟩
    refine ⟨z - x, y - z, ?_, ?_, ?_⟩
    · rw [map_sub, hz, sub_self]
    · rw [map_sub, hz', sub_self]
    · abel
  · rintro ⟨u, v, hu, hv, h⟩
    refine ⟨x + u, ?_, ?_⟩
    · rw [map_add, hu, add_zero]
    · rw [h, map_add g (x + u) v, hv, add_zero]

end Fiber

section RP2
variable {R : Type*} [CommRing R]

/-- The actual ten oriented triangle equations in star-tree chord gauge. -/
def FaceFlat (a23 a24 a25 a26 a34 a35 a36 a45 a46 a56 : R) : Prop :=
  a23 = 0 ∧ a24 = 0 ∧ a35 = 0 ∧ a46 = 0 ∧ a56 = 0 ∧
  a23 + a36 - a26 = 0 ∧ a24 + a45 - a25 = 0 ∧
  a25 + a56 - a26 = 0 ∧ a34 + a45 - a35 = 0 ∧ a34 + a46 - a36 = 0

/-- Exact kernel over every commutative ring, not merely real rank. -/
theorem rp2_kernel (a23 a24 a25 a26 a34 a35 a36 a45 a46 a56 : R) :
    FaceFlat a23 a24 a25 a26 a34 a35 a36 a45 a46 a56 ↔
    a23 = 0 ∧ a24 = 0 ∧ a35 = 0 ∧ a46 = 0 ∧ a56 = 0 ∧
    a26 = a25 ∧ a34 = a25 ∧ a36 = a25 ∧ a45 = a25 ∧ a25 + a25 = 0 := by
  constructor
  · rintro ⟨h23,h24,h35,h46,h56,h236,h245,h256,h345,h346⟩
    have e26 : a26 = a25 := by linear_combination h56 - h256
    have e36 : a36 = a25 := by linear_combination h236 - h23 + e26
    have e45 : a45 = a25 := by linear_combination h245 - h24
    have e34 : a34 = a25 := by linear_combination h346 - h46 + e36
    have h2 : a25 + a25 = 0 := by linear_combination h345 + h35 - e34 - e45
    exact ⟨h23,h24,h35,h46,h56,e26,e34,e36,e45,h2⟩
  · rintro ⟨h23,h24,h35,h46,h56,e26,e34,e36,e45,h2⟩
    simp [FaceFlat,h23,h24,h35,h46,h56,e26,e34,e36,e45,h2]

theorem rp2_real_no_hidden (a23 a24 a25 a26 a34 a35 a36 a45 a46 a56 : ℝ)
    (h : FaceFlat a23 a24 a25 a26 a34 a35 a36 a45 a46 a56) :
    a25 = 0 := by
  have ht := (rp2_kernel a23 a24 a25 a26 a34 a35 a36 a45 a46 a56).mp h
  rcases ht with ⟨_,_,_,_,_,_,_,_,_,h2⟩
  linarith

theorem rp2_binary_hidden :
    FaceFlat (0 : ZMod 2) 0 1 1 1 0 1 1 0 0 ∧ (1 : ZMod 2) ≠ 0 := by
  constructor
  · apply (rp2_kernel (0 : ZMod 2) 0 1 1 1 0 1 1 0 0).mpr
    decide
  · decide

end RP2

/-- Scalar algebra of character-sector selection, separate from geometry. -/
theorem sector_selection {K : Type*} [Field K] (m n s z : K)
    (h : m * z = (n * s) * z) (hne : m ≠ n * s) : z = 0 := by
  have hz : (m - n * s) * z = 0 := by linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

#print axioms fiberEquiv
#print axioms fiber_card
#print axioms same_obs_iff
#print axioms target_fiber
#print axioms rectangle_iff
#print axioms rp2_kernel
#print axioms rp2_real_no_hidden
#print axioms rp2_binary_hidden
#print axioms sector_selection

end Nightfall.IntegralHolonomy
