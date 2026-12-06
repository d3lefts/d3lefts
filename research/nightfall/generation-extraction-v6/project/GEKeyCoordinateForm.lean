import GEKeyTraceBasis


namespace Nightfall.GEv6.FullRank
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section
variable {D U V : Type*} [Fintype D] [DecidableEq D] [Fintype U] [Fintype V]

/-- Bilinear coordinate expansion for arbitrary simple operator families
in the faithful trace pairing. -/
theorem trace_pair_coordinate_sum (ρ : Sq D) (A : U → Sq D) (B : V → Sq D)
    (x : U → ℂ) (y : V → ℂ) :
    tracePair ρ (∑ i, x i • A i) (∑ j, y j • B j) =
      star x ⬝ᵥ ((fun i j => tracePair ρ (A i) (B j) : Matrix U V ℂ) *ᵥ y) := by
  have hL (a b c : Sq D) : tracePair ρ (a+b) c = tracePair ρ a c + tracePair ρ b c := by
    simp [tracePair, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  have hR (a b c : Sq D) : tracePair ρ a (b+c) = tracePair ρ a b + tracePair ρ a c := by
    simp [tracePair, Matrix.mul_add, Matrix.trace_add]
  have sumL (s : Finset U) (C : Sq D) :
      tracePair ρ (∑ i ∈ s, x i • A i) C = ∑ i ∈ s, tracePair ρ (x i • A i) C := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [tracePair]
    | @insert i s hi ih => simp [Finset.sum_insert hi, hL, ih]
  have sumR (s : Finset V) (C : Sq D) :
      tracePair ρ C (∑ j ∈ s, y j • B j) = ∑ j ∈ s, tracePair ρ C (y j • B j) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [tracePair]
    | @insert j s hj ih => simp [Finset.sum_insert hj, hR, ih]
  rw [sumL]
  unfold dotProduct Matrix.mulVec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sumR]
  change (∑ j, tracePair ρ (x i • A i) (y j • B j)) =
    star (x i) * (∑ j, tracePair ρ (A i) (B j) * y j)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trace_pair_smul]
  change _ = star (x i) * (tracePair ρ (A i) (B j) * y j)
  ring

/-- For any weighted orthonormal operator basis, the trace norm square
is exactly the coordinate dot product, with no operator norm substituted. -/
theorem trace_pair_basis_energy {I : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq U] (ρ : Sq D) (L : Sq I →ₗ[ℂ] Sq D)
    (A : Module.Basis U ℂ (Sq I))
    (hA : ∀ u v, tracePair ρ (L (A u)) (L (A v)) = if u = v then 1 else 0)
    (X : Sq I) :
    tracePair ρ (L X) (L X) =
      star (fun i => A.repr X i) ⬝ᵥ (fun i => A.repr X i) := by
  have hx : L X = ∑ i, A.repr X i • L (A i) := by
    calc
      L X = L (∑ i, A.repr X i • A i) := congrArg L (A.sum_repr X).symm
      _ = _ := by simp only [map_sum, map_smul]
  have hm : (fun i j => tracePair ρ (L (A i)) (L (A j)) : Matrix U U ℂ) = (1 : Matrix U U ℂ) := by
    apply Matrix.ext
    intro i j
    change tracePair ρ (L (A i)) (L (A j)) = (1 : Matrix U U ℂ) i j
    rw [hA, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [hx, trace_pair_coordinate_sum, hm]
  change star (fun i => A.repr X i) ⬝ᵥ
      ((1 : Matrix U U ℂ) *ᵥ (fun i => A.repr X i)) =
    star (fun i => A.repr X i) ⬝ᵥ (fun i => A.repr X i)
  exact congrArg (fun v : U → ℂ => star (fun i => A.repr X i) ⬝ᵥ v)
    (Matrix.one_mulVec (fun i => A.repr X i))
/-- A full-size trace-orthonormal operator family spans the actual
matrix space. This is the step that prevents a product family from
silently proving a claim only for product observables. -/
theorem faithful_trace_basis_of_gram {I : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq U] [Nonempty U] (ρ : Sq D) (hρ : ρ.PosDef)
    (L : Sq I →ₗ[ℂ] Sq D) (hL : Function.Injective L) (A : U → Sq I)
    (hA : ∀ i j, tracePair ρ (L (A i)) (L (A j)) = if i = j then 1 else 0)
    (hdim : Fintype.card U = Module.finrank ℂ (Sq I)) :
    ∃ b : Module.Basis U ℂ (Sq I), ∀ i, b i = A i := by
  letI core : InnerProductSpace.Core ℂ (Sq I) := faithful_trace_core ρ hρ L hL
  letI : NormedAddCommGroup (Sq I) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (Sq I) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (Sq I))
  have ho : Orthonormal ℂ A := orthonormal_iff_ite.mpr hA
  exact ⟨basisOfOrthonormalOfCardEqFinrank ho hdim,
    fun i => congrFun (coe_basisOfOrthonormalOfCardEqFinrank ho hdim) i⟩
end
end Nightfall.GEv6.FullRank
