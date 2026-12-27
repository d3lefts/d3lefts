import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/- Infinitesimal identities for Section 19.
D acts by the same transport E on both smearing spaces.
H has a possibly inhomogeneous potential A. -/
namespace SpatialWave
section Brackets
variable {W T : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup T] [Module ℝ T]
variable (b : W →ₗ[ℝ] W →ₗ[ℝ] W)
variable (jac : ∀ x y z, b (b x y) z = b x (b y z) - b y (b x z))
variable (q : T →ₗ[ℝ] W) (p : T → W) (A E L : T → T) (D H : W)
variable (dx : ∀ f, b D (q f) = q (E f)) (dp : ∀ f, b D (p f) = p (E f))
variable (hx : ∀ f, b H (q f) = -p f) (hp : ∀ f, b H (p f) = q (A f))
variable (comm : ∀ f, L f = (-1/2 : ℝ) • (E (A f) - A (E f)))
include jac dx dp hx hp comm

theorem strain (f : T) :
    b ((-1/2 : ℝ) • b D H) (q f) = 0 ∧
    b ((-1/2 : ℝ) • b D H) (p f) = q (L f) := by
  constructor
  · rw [map_smul, LinearMap.smul_apply, jac, hx, dx, map_neg, dp, hx, sub_self, smul_zero]
  · rw [map_smul, LinearMap.smul_apply, jac, hp, dx, dp, hp, comm, map_smul, map_sub]

theorem diagonal (f : T) :
    b (b ((-1/2 : ℝ) • b D H) H) (q f) = -q (L f) ∧
    b (b ((-1/2 : ℝ) • b D H) H) (p f) = p (L f) := by
  have h := strain b jac q p A E L D H dx dp hx hp comm
  constructor
  · rw [jac, hx, map_neg, (h f).2, (h f).1, map_zero, sub_zero]
  · rw [jac, hp, (h (A f)).1, (h f).2, hx, zero_sub, neg_neg]

theorem arbitraryOrder (n : ℕ) :
    ∃ Y, ∀ f, b Y (q f) = 0 ∧ b Y (p f) = q (L^[n+1] f) := by
  have step := strain b jac q p A E L D H dx dp hx hp comm
  have d := diagonal b jac q p A E L D H dx dp hx hp comm
  induction n with
  | zero =>
    refine ⟨(-1/2 : ℝ) • b D H, fun f => ?_⟩
    simpa using step f
  | succ n ih =>
    obtain ⟨Y, h⟩ := ih
    refine ⟨(-1/2 : ℝ) • b (b ((-1/2 : ℝ) • b D H) H) Y, fun f => ?_⟩
    constructor
    · rw [map_smul, LinearMap.smul_apply, jac, (h f).1, map_zero,
          (d f).1, map_neg, (h (L f)).1, neg_zero, sub_zero, smul_zero]
    · rw [map_smul, LinearMap.smul_apply, jac, (h f).2, (d _).1, (d f).2,
          (h (L f)).2, ← Function.iterate_succ_apply' L (n+1) f,
          ← Function.iterate_succ_apply L (n+1) f]
      module
end Brackets

theorem oppositeModes (s t : ℝ) (ht : t = -s) (hs : s^2 = 1) :
    s + t = 0 ∧ 1 + s*t = 0 := by
  rw [ht, mul_neg, ← pow_two, hs]
  simp

theorem sameDirection (s t : ℝ) (ht : t = s) (hs : s^2 = 1) :
    s + t = 2*s ∧ 1 + s*t = 2 := by
  rw [ht, ← pow_two, hs]
  constructor <;> ring
end SpatialWave

#print axioms SpatialWave.strain
#print axioms SpatialWave.diagonal
#print axioms SpatialWave.arbitraryOrder
#print axioms SpatialWave.oppositeModes
#print axioms SpatialWave.sameDirection
