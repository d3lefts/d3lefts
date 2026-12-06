import GSPQuantumCore

namespace Nightfall.GSP.Quantum

open scoped InnerProductSpace BigOperators

section FiniteDilation

variable {H Y N : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [NormedAddCommGroup N] [InnerProductSpace ℂ N]

/-- A finite ensemble of subnormalized pure-state vectors. Its
density operator is the sum of their rank-one outer products.
Weights are absorbed into the vectors; zero vectors are permitted. -/
def ensembleSupport {P : Type} (v : P → H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range v)

/-- The Born probability of an outcome represented by a dilation
sector, on the ensemble (the input need not be normalized). -/
noncomputable def sectorMass {P : Type} [Fintype P]
    (L : H →ₗ[ℂ] Y) (v : P → H) : ℝ :=
  ∑ p, ‖L (v p)‖ ^ 2

theorem sectorMass_nonnegative {P : Type} [Fintype P]
    (L : H →ₗ[ℂ] Y) (v : P → H) : 0 ≤ sectorMass L v := by
  unfold sectorMass
  exact Finset.sum_nonneg (fun p _ => sq_nonneg _)

/-- A zero-probability outcome annihilates the whole support, not just
one representative of the encoded mixed state. -/
theorem zero_sector_on_support {P : Type} [Fintype P]
    (L : H →ₗ[ℂ] Y) (v : P → H) (h : sectorMass L v = 0) :
    ∀ u ∈ ensembleSupport v, L u = 0 := by
  classical
  have hz : ∀ p : P, L (v p) = 0 := by
    intro p
    have hle : ‖L (v p)‖ ^ 2 ≤ sectorMass L v := by
      unfold sectorMass
      exact Finset.single_le_sum (fun q _ => sq_nonneg ‖L (v q)‖)
        (Finset.mem_univ p)
    rw [h] at hle
    have hn : ‖L (v p)‖ = 0 := by nlinarith [norm_nonneg (L (v p))]
    exact norm_eq_zero.mp hn
  have hs : ensembleSupport v ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro u ⟨p, rfl⟩
    exact LinearMap.mem_ker.mpr (hz p)
  intro u hu
  exact LinearMap.mem_ker.mp (hs hu)

/-- Exact output distinction for arbitrary finite mixed-state
ensembles in a binary Stinespring measurement. This proves the
support-level data-processing statement from zero Born probabilities. -/
theorem mixed_binary_distinction {P Q : Type} [Fintype P] [Fintype Q]
    (test : BinaryTest H Y N) (u : P → H) (v : Q → H)
    (hu : sectorMass test.no u = 0)
    (hv : sectorMass test.yes v = 0) :
    OrthogonalSupports (ensembleSupport u) (ensembleSupport v) :=
  binary_test_separates test _ _
    (zero_sector_on_support test.no u hu)
    (zero_sector_on_support test.yes v hv)

/-- A sequence of isometric channel/measurement dilations can be
composed without losing the exact inner-product preservation law. -/
def precomposeTest {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (test : BinaryTest H Y N) (V : G →ₗ[ℂ] H)
    (hV : ∀ x y, inner ℂ (V x) (V y) = inner ℂ x y) :
    BinaryTest G Y N where
  yes := test.yes.comp V
  no := test.no.comp V
  preserve := by
    intro x y
    change inner ℂ (test.yes (V x)) (test.yes (V y)) +
      inner ℂ (test.no (V x)) (test.no (V y)) = inner ℂ x y
    rw [test.preserve,hV]

end FiniteDilation

section ProductDistinction

variable {H R J Y N : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [NormedAddCommGroup N] [InnerProductSpace ℂ N]

/-- The defining inner-product identity of the Hilbert tensor
product on pure product vectors. A product preparation of independent
mixed states uses all pairs of their subnormalized ensemble vectors. -/
structure ProductPreparation (H R J : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] where
  tensor : H → R → J
  inner_tensor : ∀ u v r s,
    inner ℂ (tensor u r) (tensor v s) = inner ℂ u v * inner ℂ r s

def productEnsemble {P Q : Type} (T : ProductPreparation H R J)
    (u : P → H) (r : Q → R) : P × Q → J :=
  fun z => T.tensor (u z.1) (r z.2)

/-- Orthogonality on every pair of ensemble generators extends to
the density supports by conjugate linearity and linearity. -/
theorem ensemble_orthogonal_of_generators {P Q : Type}
    (u : P → H) (v : Q → H)
    (h : ∀ p q, inner ℂ (u p) (v q) = 0) :
    OrthogonalSupports (ensembleSupport u) (ensembleSupport v) := by
  intro x hx y hy
  have hleft : ∀ q, inner ℂ x (v q) = 0 := by
    intro q
    have hx' : x ∈ Submodule.span ℂ (Set.range u) := hx
    refine Submodule.span_induction (p := fun z _ => inner ℂ z (v q) = 0)
      ?_ ?_ ?_ ?_ hx'
    · rintro z ⟨p,rfl⟩
      exact h p q
    · simp
    · intro a b ha hb ha' hb'
      simp [inner_add_left,ha',hb']
    · intro a b hb hb'
      simp [inner_smul_left,hb']
  have hy' : y ∈ Submodule.span ℂ (Set.range v) := hy
  refine Submodule.span_induction (p := fun z _ => inner ℂ x z = 0)
    ?_ ?_ ?_ ?_ hy'
  · rintro z ⟨q,rfl⟩
    exact hleft q
  · simp
  · intro a b ha hb ha' hb'
    simp [inner_add_right,ha',hb']
  · intro a b hb hb'
    simp [inner_smul_right,hb']

/-- A common normalized rest factor has a nonzero ensemble vector.
For exact distinguishing measurements, a nonzero common vector
cancels from the tensor inner product. This proves the product
initialization step in both Theorem 6.4 and Corollary 6.5. -/
theorem distinguish_product_sender {P Q W : Type}
    [Fintype P] [Fintype Q] [Fintype W]
    (T : ProductPreparation H R J)
    (test : BinaryTest J Y N)
    (u : P → H) (v : Q → H) (r : W → R)
    (hr : ∃ w, r w ≠ 0)
    (hu : sectorMass test.no (productEnsemble T u r) = 0)
    (hv : sectorMass test.yes (productEnsemble T v r) = 0) :
    OrthogonalSupports (ensembleSupport u) (ensembleSupport v) := by
  have h := mixed_binary_distinction test _ _ hu hv
  obtain ⟨w,hw⟩ := hr
  have hr0 : inner ℂ (r w) (r w) ≠ 0 := by
    intro he
    exact hw (inner_self_eq_zero.mp he)
  apply ensemble_orthogonal_of_generators u v
  intro p q
  have hp : T.tensor (u p) (r w) ∈ ensembleSupport (productEnsemble T u r) :=
    Submodule.subset_span ⟨(p,w),rfl⟩
  have hq : T.tensor (v q) (r w) ∈ ensembleSupport (productEnsemble T v r) :=
    Submodule.subset_span ⟨(q,w),rfl⟩
  have he := h _ hp _ hq
  rw [T.inner_tensor] at he
  exact (mul_eq_zero.mp he).resolve_right hr0

end ProductDistinction

end Nightfall.GSP.Quantum
