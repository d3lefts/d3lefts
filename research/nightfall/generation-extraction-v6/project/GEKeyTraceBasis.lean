import GEFaithfulCorrelationCompact
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section
variable {D I J : Type*} [Fintype D] [Fintype I] [Fintype J]
variable [DecidableEq D] [DecidableEq I] [DecidableEq J]

/-- An injected observable space inherits the actual faithful trace pairing. -/
def faithful_trace_core (ρ : Sq I) (hρ : ρ.PosDef)
    (L : Sq D →ₗ[ℂ] Sq I) (hL : Function.Injective L) :
    InnerProductSpace.Core ℂ (Sq D) where
  inner x y := tracePair ρ (L x) (L y)
  conj_inner_symm x y := trace_pair_swap hρ.isHermitian (L y) (L x)
  re_inner_nonneg x := by
    rw [RCLike.re_eq_complex_re]
    by_cases hx : L x = 0
    · simp [hx, tracePair]
    · exact (faithful_pair_positive hρ hx).le
  add_left x y z := by
    simp [tracePair, Matrix.conjTranspose_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.trace_add]
  smul_left x y r := by
    rw [map_smul]
    simpa using trace_pair_smul ρ (L x) (L y) r 1
  definite x hx := by
    by_contra hne
    have hLne : L x ≠ 0 := fun he => hne (hL (he.trans L.map_zero.symm))
    have hp := faithful_pair_positive hρ hLne
    simpa [hx] using hp

/-- A norm-one unit belongs to an orthonormal coordinate basis for the
actual trace pairing. The output uses algebraic bases, so the underlying
weighted norm does not leak out as a competing matrix norm instance. -/
theorem faithful_trace_orthonormal_coordinates (ρ : Sq I) (hρ : ρ.PosDef)
    (L : Sq D →ₗ[ℂ] Sq I) (hL : Function.Injective L)
    (u : Sq D) (hu : tracePair ρ (L u) (L u) = 1) :
    ∃ (s : Finset (Sq D)) (b : Module.Basis s ℂ (Sq D)),
      u ∈ s ∧ (∀ i, b i = i.1) ∧
      (∀ i j, tracePair ρ (L (b i)) (L (b j)) = if i = j then 1 else 0) := by
  classical
  letI core : InnerProductSpace.Core ℂ (Sq D) := faithful_trace_core ρ hρ L hL
  letI : NormedAddCommGroup (Sq D) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (Sq D) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (Sq D))
  let V : Set (Sq D) := {u}
  have hv : Orthonormal ℂ ((↑) : V → Sq D) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have hi : i.1 = u := i.2
    have hj : j.1 = u := j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    change tracePair ρ (L i.1) (L j.1) = _
    simp [hi, hj, hij, hu]
  obtain ⟨s, b, hs, hb⟩ := hv.exists_orthonormalBasis_extension
  refine ⟨s, b.toBasis, hs (by simp [V]), ?_, ?_⟩
  · intro i
    exact congrFun hb i
  · intro i j
    exact orthonormal_iff_ite.mp b.orthonormal i j

def faithful_left_linear : Sq I →ₗ[ℂ] Sq (I × J) where
  toFun := localLeft
  map_add' A B := Matrix.add_kronecker A B (1 : Sq J)
  map_smul' a A := Matrix.smul_kronecker a A (1 : Sq J)

def faithful_right_linear : Sq J →ₗ[ℂ] Sq (I × J) where
  toFun := localRight
  map_add' A B := Matrix.kronecker_add (1 : Sq I) A B
  map_smul' a A := Matrix.kronecker_smul a (1 : Sq I) A

theorem faithful_left_coordinates [Nonempty J]
    (ρ : Sq (I × J)) (hρ : ρ.PosDef) (ht : ρ.trace = 1) :
    ∃ (s : Finset (Sq I)) (b : Module.Basis s ℂ (Sq I)),
      1 ∈ s ∧ (∀ i, b i = i.1) ∧
      (∀ i j, tracePair ρ (localLeft (J:=J) (b i)) (localLeft (J:=J) (b j)) =
        if i = j then 1 else 0) := by
  apply faithful_trace_orthonormal_coordinates ρ hρ faithful_left_linear localLeft_injective
  change tracePair ρ (localLeft (J:=J) 1) (localLeft (J:=J) 1) = 1
  simp [localLeft, Matrix.one_kronecker_one, tracePair, ht]

theorem faithful_right_coordinates [Nonempty I]
    (ρ : Sq (I × J)) (hρ : ρ.PosDef) (ht : ρ.trace = 1) :
    ∃ (s : Finset (Sq J)) (b : Module.Basis s ℂ (Sq J)),
      1 ∈ s ∧ (∀ i, b i = i.1) ∧
      (∀ i j, tracePair ρ (localRight (I:=I) (b i)) (localRight (I:=I) (b j)) =
        if i = j then 1 else 0) := by
  apply faithful_trace_orthonormal_coordinates ρ hρ faithful_right_linear localRight_injective
  change tracePair ρ (localRight (I:=I) 1) (localRight (I:=I) 1) = 1
  simp [localRight, Matrix.one_kronecker_one, tracePair, ht]
end
end Nightfall.GEv6.FullRank
