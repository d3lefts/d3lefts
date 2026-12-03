import GEOrbitRealization

/-!
The semantic orbit reduction for an integer Walsh table. The concrete
BitVec dot-product/transpose identity and the representative computations
are separate obligations. No assumption that a supplied table is correct.
-/
namespace Nightfall.GEv6

open Finset

def orbitWalshSum {V : Type*} [Fintype V]
    (sgn : V → V → ℤ) (F : V → ℤ) (u : V) : ℤ :=
  ∑ x, F x * sgn u x

theorem orbitWalsh_generator {V : Type*} [Fintype V]
    (sgn : V → V → ℤ) (F : V → ℤ) (g : V → V) (t : V ≃ V)
    (hF : ∀ x, F (t x) = F x)
    (hsgn : ∀ u x, sgn (g u) x = sgn u (t x)) (u : V) :
    orbitWalshSum sgn F (g u) = orbitWalshSum sgn F u := by
  unfold orbitWalshSum
  calc
    (∑ x, F x * sgn (g u) x) = ∑ x, F (t x) * sgn u (t x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hF, hsgn]
    _ = ∑ x, F x * sgn u x :=
      Equiv.sum_comp t (fun x => F x * sgn u x)

theorem orbitWalsh_at_rep {V : Type*} [Fintype V]
    (label distance parent : V → ℕ) (rep : ℕ → V) (gen : ℕ → V → V)
    (hroot : ∀ x, distance x = 0 → x = rep (label x))
    (hparent : ∀ x, 0 < distance x →
      parent x < 11 ∧ label (gen (parent x) x) = label x ∧
        distance (gen (parent x) x) < distance x)
    (sgn : V → V → ℤ) (F : V → ℤ) (transpose : ℕ → V ≃ V)
    (hF : ∀ g < 11, ∀ x, F (transpose g x) = F x)
    (hsgn : ∀ g < 11, ∀ u x, sgn (gen g u) x = sgn u (transpose g x))
    (u : V) :
    orbitWalshSum sgn F u = orbitWalshSum sgn F (rep (label u)) := by
  let P : V → Prop := fun v =>
    orbitWalshSum sgn F v = orbitWalshSum sgn F (rep (label u))
  have hP : ∀ g < 11, ∀ v, P v ↔ P (gen g v) := by
    intro g hg v
    dsimp only [P]
    rw [orbitWalsh_generator sgn F (gen g) (transpose g) (hF g hg) (hsgn g hg) v]
  exact (orbit_parent_transport label distance parent rep gen hroot hparent P hP u).mpr rfl

private def orbitGenPerm (g : ℕ) (hg : g < 11) : BitVec 16 ≃ BitVec 16 where
  toFun := orbitGenerator g
  invFun := orbitGenerator g
  left_inv := orbitGenerator_involutive g hg
  right_inv := orbitGenerator_involutive g hg

private def swapAllFactors : BitVec 16 ≃ BitVec 16 :=
  (((orbitGenPerm 0 (by decide)).trans (orbitGenPerm 2 (by decide))).trans
    (orbitGenPerm 4 (by decide))).trans (orbitGenPerm 6 (by decide))

/-- Swap/permutation generators are self-transpose. A shear's
matrix transpose is conjugate by the all-factor basis swap. -/
def orbitTranspose (g : ℕ) : BitVec 16 ≃ BitVec 16 :=
  if hg : g < 11 then
    if g = 1 ∨ g = 3 ∨ g = 5 ∨ g = 7 then
      (swapAllFactors.trans (orbitGenPerm g hg)).trans swapAllFactors
    else orbitGenPerm g hg
  else Equiv.refl _

theorem orbitTranspose_label (g : ℕ) (x : BitVec 16) :
    orbitIndex (orbitTranspose g x) = orbitIndex x := by
  unfold orbitTranspose
  split_ifs with hg hs
  · have hJ (y : BitVec 16) : orbitIndex (swapAllFactors y) = orbitIndex y := by
      change orbitIndex (orbitGenerator 6 (orbitGenerator 4
        (orbitGenerator 2 (orbitGenerator 0 y)))) = orbitIndex y
      simp only [orbit_index_invariant 6 (by decide), orbit_index_invariant 4 (by decide),
        orbit_index_invariant 2 (by decide), orbit_index_invariant 0 (by decide)]
    change orbitIndex (swapAllFactors (orbitGenerator g (swapAllFactors x))) = orbitIndex x
    rw [hJ, orbit_index_invariant g hg, hJ]
  · exact orbit_index_invariant g hg x
  · rfl

/-- The bit-level transpose identity is the remaining analytic hypothesis
before checking only the 30 integer representative sums. -/
theorem orbitWalsh_mask_of_transpose (sgn : BitVec 16 → BitVec 16 → ℤ)
    (f : ℕ → ℤ)
    (hsgn : ∀ g < 11, ∀ u x,
      sgn (orbitGenerator g u) x = sgn u (orbitTranspose g x))
    (u : BitVec 16) :
    orbitWalshSum sgn (fun x => f (orbitIndex x)) u =
      orbitWalshSum sgn (fun x => f (orbitIndex x))
        (orbitRepresentative (orbitIndex u)) := by
  apply orbitWalsh_at_rep orbitIndex orbitDistance orbitParent
    orbitRepresentative orbitGenerator orbit_root orbit_parent_facts
    sgn (fun x => f (orbitIndex x)) orbitTranspose _ hsgn u
  intro g _ x
  simp only [orbitTranspose_label]

end Nightfall.GEv6
