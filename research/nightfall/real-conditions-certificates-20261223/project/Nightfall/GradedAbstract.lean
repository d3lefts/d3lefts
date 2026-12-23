import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-!
# Graded pieces of a convolution of two chains (abstract form)

For decreasing chains `U i ⊆ M` and `V j ⊆ N` of subspaces of vector spaces, with
`T s = Σ_{i+j=s} U i ⊗ V j ⊆ M ⊗ N`, the graded piece `T r / T (r+1)` is isomorphic to
`Π_{i ≤ r} (U i / U (i+1)) ⊗ (V (r-i) / V (r-i+1))`.
-/

open TensorProduct

namespace Nightfall.Calculus

variable {K : Type} [Field K] {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N]

/-- The convolution of two chains, `T s = Σ_{i ≤ s} U i ⊗ V (s - i)`. -/
noncomputable def chainConv (U : ℕ → Submodule K M) (V : ℕ → Submodule K N) (s : ℕ) :
    Submodule K (M ⊗[K] N) :=
  ⨆ i ∈ Finset.range (s + 1), Submodule.map₂ (TensorProduct.mk K M N) (U i) (V (s - i))

/-- The graded piece of a chain. -/
def grPiece (U : ℕ → Submodule K M) (i : ℕ) : Type :=
  ↥(U i) ⧸ (U (i + 1)).comap (U i).subtype

noncomputable instance (U : ℕ → Submodule K M) (i : ℕ) : AddCommGroup (grPiece U i) :=
  Submodule.Quotient.addCommGroup _

noncomputable instance (U : ℕ → Submodule K M) (i : ℕ) : Module K (grPiece U i) :=
  Submodule.Quotient.module _

/-- The quotient map onto a graded piece. -/
noncomputable def grMk (U : ℕ → Submodule K M) (i : ℕ) : ↥(U i) →ₗ[K] grPiece U i :=
  ((U (i + 1)).comap (U i).subtype).mkQ

theorem grMk_surjective (U : ℕ → Submodule K M) (i : ℕ) : Function.Surjective (grMk U i) :=
  Submodule.mkQ_surjective _

theorem grMk_eq_zero (U : ℕ → Submodule K M) (i : ℕ) (x : U i) :
    grMk U i x = 0 ↔ (x : M) ∈ U (i + 1) :=
  Submodule.Quotient.mk_eq_zero _

variable (U : ℕ → Submodule K M) (V : ℕ → Submodule K N)

theorem tmul_mem_chainConv {s i : ℕ} (hi : i ≤ s) {u : M} {v : N} (hu : u ∈ U i)
    (hv : v ∈ V (s - i)) : u ⊗ₜ[K] v ∈ chainConv U V s := by
  have h : u ⊗ₜ[K] v ∈ Submodule.map₂ (TensorProduct.mk K M N) (U i) (V (s - i)) :=
    Submodule.apply_mem_map₂ _ hu hv
  exact (le_iSup₂ (f := fun i (_ : i ∈ Finset.range (s + 1)) =>
    Submodule.map₂ (TensorProduct.mk K M N) (U i) (V (s - i))) i
    (Finset.mem_range.mpr (by omega))) h

/-- To show `chainConv U V s ≤ W` it suffices to check pure tensors. -/
theorem chainConv_le {s : ℕ} {W : Submodule K (M ⊗[K] N)}
    (h : ∀ i ≤ s, ∀ u ∈ U i, ∀ v ∈ V (s - i), u ⊗ₜ[K] v ∈ W) : chainConv U V s ≤ W := by
  refine iSup₂_le fun i hi => ?_
  rw [Submodule.map₂_le]
  intro u hu v hv
  exact h i (by simpa [Nat.lt_succ_iff] using hi) u hu v hv


/-! ## Retractions, sections and the comparison maps -/

/-- A linear retraction of `M` onto a subspace. -/
noncomputable def retr (W : Submodule K M) : M →ₗ[K] W :=
  W.projectionOnto (Classical.choose W.exists_isCompl)
    (Classical.choose_spec W.exists_isCompl)

theorem retr_apply_mem (W : Submodule K M) (x : W) : retr W (x : M) = x :=
  Submodule.projectionOnto_apply_left _ x

/-- The graded projection `M → U i / U (i+1)`. -/
noncomputable def gproj (i : ℕ) : M →ₗ[K] grPiece U i :=
  grMk U i ∘ₗ retr (U i)

theorem gproj_of_mem {i : ℕ} {u : M} (hu : u ∈ U i) :
    gproj U i u = grMk U i ⟨u, hu⟩ := by
  simp only [gproj, LinearMap.comp_apply]
  exact congrArg _ (retr_apply_mem (U i) ⟨u, hu⟩)

theorem gproj_of_mem_succ (hU : Antitone U) {i : ℕ} {u : M} (hu : u ∈ U (i + 1)) :
    gproj U i u = 0 := by
  rw [gproj_of_mem U (hU (Nat.le_succ i) hu), grMk_eq_zero]
  exact hu

/-- A linear section of the quotient map `U i → U i / U (i+1)`. -/
noncomputable def gsec (i : ℕ) : grPiece U i →ₗ[K] U i :=
  Classical.choose ((grMk U i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (grMk_surjective U i)))

theorem mkQ_gsec (i : ℕ) (x : grPiece U i) : grMk U i (gsec U i x) = x := by
  have := Classical.choose_spec ((grMk U i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (grMk_surjective U i)))
  exact LinearMap.congr_fun this x

theorem sub_gsec_mem {i : ℕ} {u : M} (hu : u ∈ U i) :
    u - (gsec U i (grMk U i ⟨u, hu⟩) : M) ∈ U (i + 1) := by
  have h : grMk U i (⟨u, hu⟩ - gsec U i (grMk U i ⟨u, hu⟩)) = 0 := by
    rw [map_sub, mkQ_gsec, sub_self]
  rw [grMk_eq_zero] at h
  simpa using h

/-! ## The comparison map and the graded isomorphism -/

variable (r : ℕ)

/-- Component projections `M ⊗ N → (U i / U (i+1)) ⊗ (V (r-i) / V (r-i+1))`. -/
noncomputable def gcomp : M ⊗[K] N →ₗ[K] ∀ i : Fin (r + 1), grPiece U i ⊗[K] grPiece V (r - i) :=
  LinearMap.pi fun i => TensorProduct.map (gproj U i) (gproj V (r - i))

/-- Lifting graded pieces back into `M ⊗ N`. -/
noncomputable def glift : (∀ i : Fin (r + 1), grPiece U i ⊗[K] grPiece V (r - i)) →ₗ[K] M ⊗[K] N :=
  ∑ i : Fin (r + 1), TensorProduct.map ((U i).subtype ∘ₗ gsec U i)
    ((V (r - i)).subtype ∘ₗ gsec V (r - i)) ∘ₗ LinearMap.proj i

theorem glift_single (i : Fin (r + 1)) (x : grPiece U i) (y : grPiece V (r - i)) :
    glift U V r (Pi.single i (x ⊗ₜ[K] y)) = (gsec U i x : M) ⊗ₜ[K] (gsec V (r - i) y : N) := by
  classical
  simp only [glift, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero]
  · simp

theorem glift_mem (z : ∀ i : Fin (r + 1), grPiece U i ⊗[K] grPiece V (r - i)) :
    glift U V r z ∈ chainConv U V r := by
  simp only [glift, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  induction z i using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.map_tmul]
    exact tmul_mem_chainConv U V (Nat.lt_succ_iff.mp i.2) (gsec U i x).2 (gsec V (r - i) y).2
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

variable {U V}

theorem gcomp_glift (hU : Antitone U) (hV : Antitone V)
    (z : ∀ i : Fin (r + 1), grPiece U i ⊗[K] grPiece V (r - i)) :
    gcomp U V r (glift U V r z) = z := by
  classical
  have key : (gcomp U V r).comp (glift U V r) = LinearMap.id := by
    refine LinearMap.pi_ext' fun i => ?_
    refine TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_single, LinearMap.id_comp]
    rw [glift_single]
    funext k
    simp only [gcomp, LinearMap.pi_apply, TensorProduct.map_tmul]
    by_cases hk : k = i
    · subst hk
      rw [gproj_of_mem U (gsec U k x).2, gproj_of_mem V (gsec V (r - k) y).2]
      rw [mkQ_gsec, mkQ_gsec, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hk]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with h | h
      · rw [gproj_of_mem_succ U hU (hU h (gsec U i x).2), TensorProduct.zero_tmul]
      · have hv : (gsec V (r - i) y : N) ∈ V (r - k + 1) :=
          hV (by have := k.2; have := i.2; omega) (gsec V (r - i) y).2
        rw [gproj_of_mem_succ V hV hv, TensorProduct.tmul_zero]
  exact LinearMap.congr_fun key z

theorem gcomp_succ (hU : Antitone U) (hV : Antitone V) :
    chainConv U V (r + 1) ≤ LinearMap.ker (gcomp U V r) := by
  refine chainConv_le U V fun i hi u hu v hv => ?_
  rw [LinearMap.mem_ker]
  funext k
  simp only [gcomp, LinearMap.pi_apply, TensorProduct.map_tmul, Pi.zero_apply]
  by_cases h : (k : ℕ) + 1 ≤ i
  · rw [gproj_of_mem_succ U hU (hU h hu), TensorProduct.zero_tmul]
  · have hv' : v ∈ V (r - k + 1) := hV (by have := k.2; omega) hv
    rw [gproj_of_mem_succ V hV hv', TensorProduct.tmul_zero]

theorem chainConv_le_lift_sup :
    chainConv U V r ≤ LinearMap.range (glift U V r) ⊔ chainConv U V (r + 1) := by
  classical
  refine chainConv_le U V fun i hi u hu v hv => ?_
  set x := grMk U i ⟨u, hu⟩
  set y := grMk V (r - i) ⟨v, hv⟩
  have hu' := sub_gsec_mem U hu
  have hv' := sub_gsec_mem V hv
  set u₀ : M := (gsec U i x : M)
  set v₀ : N := (gsec V (r - i) y : N)
  have hsplit : u ⊗ₜ[K] v = u₀ ⊗ₜ[K] v₀ + (u₀ ⊗ₜ[K] (v - v₀) + (u - u₀) ⊗ₜ[K] v) := by
    rw [TensorProduct.tmul_sub, TensorProduct.sub_tmul]; abel
  rw [hsplit]
  refine Submodule.add_mem_sup ?_ ?_
  · refine ⟨Pi.single (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (r + 1)) (x ⊗ₜ[K] y), ?_⟩
    exact glift_single U V r ⟨i, Nat.lt_succ_of_le hi⟩ x y
  · refine Submodule.add_mem _ ?_ ?_
    · exact tmul_mem_chainConv U V (by omega) (gsec U i x).2
        (by rw [show r + 1 - i = r - i + 1 by omega]; exact hv')
    · exact tmul_mem_chainConv U V (s := r + 1) (i := i + 1) (by omega) hu'
        (by rw [show r + 1 - (i + 1) = r - i by omega]; exact hv)

/-- The comparison map restricted to `T r`. -/
noncomputable def gcompT : ↥(chainConv U V r) →ₗ[K]
    ∀ i : Fin (r + 1), grPiece U i ⊗[K] grPiece V (r - i) :=
  gcomp U V r ∘ₗ (chainConv U V r).subtype

theorem gcompT_surjective (hU : Antitone U) (hV : Antitone V) :
    Function.Surjective (gcompT (U := U) (V := V) r) := fun z =>
  ⟨⟨glift U V r z, glift_mem U V r z⟩, gcomp_glift r hU hV z⟩

theorem ker_gcompT (hU : Antitone U) (hV : Antitone V) :
    LinearMap.ker (gcompT (U := U) (V := V) r) =
      (chainConv U V (r + 1)).comap (chainConv U V r).subtype := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_comap]
  change gcomp U V r (x : M ⊗[K] N) = 0 ↔ (x : M ⊗[K] N) ∈ chainConv U V (r + 1)
  constructor
  · intro h0
    obtain ⟨a, ⟨z, rfl⟩, t, ht, hx⟩ := Submodule.mem_sup.mp (chainConv_le_lift_sup r x.2)
    have ht0 : gcomp U V r t = 0 := gcomp_succ r hU hV ht
    rw [← hx, map_add, ht0, add_zero, gcomp_glift r hU hV] at h0
    rw [← hx, h0, map_zero, zero_add]
    exact ht
  · intro h
    exact gcomp_succ r hU hV h

/-- **Graded pieces of a convolution of chains.** For decreasing chains of subspaces
`U i ⊆ M`, `V j ⊆ N`, the graded piece of `T s = Σ_{i+j=s} U i ⊗ V j` is
`T r / T (r+1) ≃ Π_{i ≤ r} (U i / U (i+1)) ⊗ (V (r-i) / V (r-i+1))`. -/
noncomputable def chainConvGradedEquiv (hU : Antitone U) (hV : Antitone V) :
    (↥(chainConv U V r) ⧸ (chainConv U V (r + 1)).comap (chainConv U V r).subtype) ≃ₗ[K]
      ∀ i : Fin (r + 1), grPiece U i ⊗[K] grPiece V (r - i) :=
  (Submodule.quotEquivOfEq ((chainConv U V (r + 1)).comap (chainConv U V r).subtype)
      (LinearMap.ker (gcompT (U := U) (V := V) r)) (ker_gcompT r hU hV).symm).trans
    (LinearMap.quotKerEquivOfSurjective (gcompT (U := U) (V := V) r)
      (gcompT_surjective r hU hV))

end Nightfall.Calculus
