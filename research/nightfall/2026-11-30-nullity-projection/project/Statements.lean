import Mathlib

/-!
Binary Character Observability v1: exact source model and review targets.
PDF SHA256 347e6d26a8aeca5d605f1d33795f8af37aec98c6c002631bad25ce444d003669.
These are propositions, not assumed theorems. No replay is authorized yet.
-/
namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators
noncomputable section

variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable instance finiteDualFintype : Fintype (V →ₗ[ZMod 2] ZMod 2) := by
  letI : Finite (V →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun f : V →ₗ[ZMod 2] ZMod 2 => (f : V → ZMod 2))
      (by intro f g h; ext v; exact congrFun h v)
  exact Fintype.ofFinite _

def frequency (a : I → V) (S : Finset I) : V := ∑ i ∈ S, a i

def retained (a : I → V) (S : Finset I) : Finset (Finset I) :=
  S.powerset.filter (fun R => frequency a R = frequency a S)

def multiplicity (a : I → V) (S : Finset I) : ℕ := (retained a S).card

def labelMap (a : I → V) (S : Finset I) : (S → ZMod 2) →ₗ[ZMod 2] V where
  toFun x := ∑ i : S, x i • a i.val
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [smul_smul, Finset.smul_sum]

def nullity (a : I → V) (S : Finset I) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.ker (labelMap a S))

def primitive (a : I → V) (S : Finset I) : Prop := nullity a S = 0

instance primitiveDecidable (a : I → V) (S : Finset I) : Decidable (primitive a S) := by
  unfold primitive
  infer_instance

def character (s : V →ₗ[ZMod 2] ZMod 2) (v : V) : ℝ :=
  if s v = 0 then 1 else -1

def source (a : I → V) (s : V →ₗ[ZMod 2] ZMod 2) : I → ℝ :=
  fun i => character s (a i)

def SignCube (x : I → ℝ) : Prop := ∀ i, x i = 1 ∨ x i = -1

abbrev Poly (I E : Type*) := Finset I → E

def Degree {E : Type*} [Zero E] (d : ℕ) (p : Poly I E) : Prop :=
  ∀ S, d < S.card → p S = 0

def evaluate {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : Poly I E) (x : I → ℝ) : E :=
  ∑ S : Finset I, (∏ i ∈ S, x i) • p S

def Bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Poly I E) (B : ℝ) : Prop :=
  ∀ x, SignCube x → ‖evaluate p x‖ ≤ B

def primitivePolynomial {E : Type*} [Zero E] (a : I → V) (p : Poly I E) : Prop :=
  ∀ S, ¬ primitive a S → p S = 0

abbrev Kernel (I : Type*) := Finset I → Finset I → ℝ

def identityKernel : Kernel I := fun S R => if S = R then 1 else 0

def H (a : I → V) : Kernel I := fun S R =>
  (if R ∈ retained a S then 1 else 0) -
  (if S = R then (multiplicity a S : ℝ) else 0)

def layer (a : I → V) (j : ℕ) : Kernel I := fun S R =>
  identityKernel S R + H a S R / ((2 : ℝ)^j - 1)

def compose (K L : Kernel I) : Kernel I := fun S R => ∑ U, K S U * L U R

/-- M_d acts first. This is the actual product in equation (projection). -/
def projectionKernel (a : I → V) : ℕ → Kernel I
  | 0 => identityKernel
  | j+1 => compose (layer a (j+1)) (projectionKernel a j)

def project {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a : I → V) (d : ℕ) (p : Poly I E) : Poly I E :=
  fun R => ∑ S, projectionKernel a d S R • p S

def W (d : ℕ) : ℝ :=
  ∏ j ∈ (Finset.range d), (1 + 2 * (Polynomial.Chebyshev.T ℝ d).eval 2 /
    ((2 : ℝ)^(j+1) - 1))

def D (d : ℕ) : ℝ := 2 * (d : ℝ)^2 * 3^(d-1)

def fiber (a : I → V) (d : ℕ) (f : V) : Finset (Finset I) :=
  univ.filter (fun S => S.card ≤ d ∧ primitive a S ∧ frequency a S = f)

def K (a : I → V) (d : ℕ) : ℕ := univ.sup (fun f : V => (fiber a d f).card)

def truncate {E : Type*} [Zero E] (J : Finset I) (p : Poly I E) : Poly I E :=
  fun S => if S ⊆ J then p S else 0

def sourceRisk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : I → V) (p g : Poly I E) : ℝ :=
  (∑ s : V →ₗ[ZMod 2] ZMod 2,
    ‖evaluate p (source a s) - evaluate g (source a s)‖^2) /
  (Fintype.card (V →ₗ[ZMod 2] ZMod 2) : ℝ)

/-- Review target for Theorem 2.1, including Hilbert/real specialization.
The coefficient kernel is fixed, not existentially replaced. -/
def ProjectionClaim (a : I → V) (d : ℕ) : Prop :=
  (∀ S, S.card ≤ d →
    (∀ R, 0 ≤ projectionKernel a d S R) ∧
    (∑ R, projectionKernel a d S R) = 1 ∧
    (∀ R, projectionKernel a d S R ≠ 0 →
      R ⊆ S ∧ primitive a R ∧ frequency a R = frequency a S)) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Poly I E), Degree d p →
      Degree d (project a d p) ∧ primitivePolynomial a (project a d p) ∧
      project a d (project a d p) = project a d p ∧
      (∀ s, evaluate (project a d p) (source a s) = evaluate p (source a s)) ∧
      (∀ B : ℝ, Bounded p B → Bounded (project a d p) (W d * B)))

/-- Exact scalar MSE target; the full-read fallback is explicit. -/
def ScalarClaim (a : I → V) (d Q : ℕ) : Prop :=
  ∀ (p : Poly I ℝ) (B : ℝ), 0 < d → 0 < Q → Degree d p → Bounded p B →
    ∃ J : Finset I, ∃ g : Poly I ℝ,
      J.card ≤ min Q (Fintype.card I) ∧
      (∀ S, ¬ S ⊆ J → g S = 0) ∧ Degree d g ∧
      sourceRisk a p g ≤ (K a d : ℝ) * (D d * W d * B)^2 / (4 * Q)

end
end Nightfall.BinaryCharacterV1
