import ClosureStatements

namespace BranchMagic

/-- A phase polynomial on all characters, with integer lifts of
coefficients modulo four: c = o + 2e + 4u. -/
def phaseExponent {J V : Type} [Fintype J] [AddMonoid V]
    (y : J → V →+ ZMod 2) (o e u : J → ℤ) (x : V) : ℤ :=
  ∑ j, (o j + 2*e j + 4*u j) * bitInt (y j x)

/-- Theorem 11.5, the pairwise phase criterion. The evaluation of the
odd-character sum is required to vanish mod two at every x, exactly
the zero functional condition. The coefficient lifts o and e may be
chosen in {0,1}; the identity itself allows arbitrary integer lifts.
All characters not simultaneously active on g,v are included in the
phase polynomial and are proved to contribute zero. -/
def thirdLevelPairCriterion : Prop :=
  ∀ (J V : Type) [Fintype J] [AddMonoid V]
    (y : J → V →+ ZMod 2) (o e u : J → ℤ) (g v : V),
    let Y := Finset.univ.filter (fun j : J => y j g = 1 ∧ y j v = 1)
    (∀ x : V,
      (phaseExponent y o e u x - phaseExponent y o e u (x+g) -
        phaseExponent y o e u (x+v) + phaseExponent y o e u (x+g+v)) % 8 = 4) ↔
      (∑ j ∈ Y, o j) % 2 = 0 ∧
      (∀ x : V, (∑ j ∈ Y, o j * bitInt (y j x)) % 2 = 0) ∧
      ((∑ j ∈ Y, o j) / 2 + ∑ j ∈ Y, e j) % 2 = 1

/-- Proposition 19.1, the nontrivial h_B lower-bound mechanism.
F is the allowed inner dual word space, p its logical parity,
ker p the inner stabilizer checks, l a minimum-weight logical word.
The selected outer coordinate i is active, so an outer dual word
nonzero at i must have another nonzero coordinate. E is the encoded
dual. The hypotheses specify the parity image and the embedded inner
checks; wt is physical Hamming weight or any subadditive weight.
The conclusion is generation of ker p by words of weight at most k.
The identification with actual physical dual codes is a separate
adapter obligation, not assumed proved by the name of this endpoint. -/
def cssSupportLower : Prop :=
  ∀ (I F : Type) [Fintype I] [DecidableEq I]
    [AddCommGroup F] [Module (ZMod 2) F]
    (p : F →ₗ[ZMod 2] ZMod 2) (l : F)
    (D : Submodule (ZMod 2) (I → ZMod 2))
    (E : Submodule (ZMod 2) (I → F))
    (i : I) (wt : F → ℕ) (d k : ℕ),
    p l = 1 → wt l = d →
    (∀ a b, wt (a-b) ≤ wt a + wt b) →
    (∀ a, p a ≠ 0 → d ≤ wt a) →
    (∀ w ∈ D, w i ≠ 0 → ∃ j, j ≠ i ∧ w j ≠ 0) →
    (∀ a ∈ E, (fun j => p (a j)) ∈ D) →
    (∀ b : F, p b = 0 → Pi.single i b ∈ E) →
    Submodule.span (ZMod 2) {a : I → F | a ∈ E ∧ (∑ j, wt (a j)) ≤ k} = E →
    Submodule.span (ZMod 2) {b : F | p b = 0 ∧ wt b ≤ k} = LinearMap.ker p

end BranchMagic
