import RetainedLabelCatalogue
import UniformCapture
import WorkPowerCollisionDichotomy
import Mathlib.Data.Finset.Sort

open scoped BigOperators NumberField
open NumberField Module Nightfall.FiniteClassification
namespace Nightfall.Flagship


variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

/-- The actual finite torsion table with no choice or supplied root list. -/
def presentationUnits (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ) : Finset Kˣ :=
  let powers := fun i : Fin pb.dim => pb.gen ^ i.val
  let B := (findDominatingBound pb.dim_pos c).val
  let M := rationalInverse (presentedGram c)
  presentedRootTable powers B M (presentedUniversalOrder powers B M)

theorem mem_presentationUnits (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (u : Kˣ) : u ∈ presentationUnits pb c ↔ IsOfFinOrder u := by
  let B := (findDominatingBound pb.dim_pos c).val
  let M := rationalInverse (presentedGram c)
  let Q := presentedUniversalOrder pb.basis B M
  have hm := rationalInverse_presentedGram_certificate pb c hc
  have hp : (fun i : Fin pb.dim => pb.gen ^ i.val) = pb.basis :=
    funext (fun i => (pb.basis_eq_pow i).symm)
  unfold presentationUnits
  simp only [hp]
  rw [presentedRootTable_complete pb c hc M hm Q (Nat.factorial_pos _) u]
  exact ⟨fun h => isOfFinOrder_iff_pow_eq_one.mpr ⟨Q,Nat.factorial_pos _,h⟩,
    presentedUniversalOrder_complete pb c hc M hm u⟩

def presentationRoots (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ) : Finset K :=
  (presentationUnits pb c).map ⟨Units.val, Units.val_injective⟩

theorem mem_presentationRoots (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (z : K) : z ∈ presentationRoots pb c ↔ z ^ NumberField.Units.torsionOrder K = 1 := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
    exact Nightfall.PoweredClosure.numberField_torsion_annihilates (u : K)
      ((Units.coeHom K).isOfFinOrder ((mem_presentationUnits pb c hc u).mp hu))
  · intro hz
    have hz₀ : z ≠ 0 := by
      intro hz'
      rw [hz', zero_pow (NumberField.Units.torsionOrder_ne_zero K)] at hz
      exact zero_ne_one hz
    let u := Units.mk0 z hz₀
    have hu : u ^ NumberField.Units.torsionOrder K = 1 := by
      apply Units.ext
      simpa [u] using hz
    exact Finset.mem_map.mpr ⟨u,(mem_presentationUnits pb c hc u).mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,NumberField.Units.torsionOrder_pos K,hu⟩), rfl⟩

def presentedUnit (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (v : presentationRoots pb c) : Kˣ :=
  Units.mk0 v.val (by
    obtain ⟨u,_,he⟩ := Finset.mem_map.mp v.property
    exact he ▸ Units.ne_zero u)

theorem presentedUnit_torsion (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (v : presentationRoots pb c) : IsOfFinOrder (presentedUnit pb c v) := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_,NumberField.Units.torsionOrder_pos K,?_⟩
  apply Units.ext
  exact (mem_presentationRoots pb c hc v.val).mp v.property

/-- The catalogue computed by running the original retained-label enumeration
    through the total integer diagonalizer and the computed torsion table. -/
def executableTorusCatalogue {m d : ℕ} {J : Type} [Fintype J]
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (a : J → Fin m → K) (α : Fin m → Fin d → ℕ) : Finset (LaurentPiece K d) :=
  let T := presentationRoots pb c
  unionLabelCatalogue pb c α (retainedLabels T a) Prod.fst
    (fun L i => presentedUnit pb c (L.2 i))

theorem executableTorusCatalogue_exact {m d : ℕ} {J : Type} [Fintype J]
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (a : J → Fin m → K) (α : Fin m → Fin d → ℕ) (x : Fin d → Kˣ) :
    binomialLocus (presentationRoots pb c) a (fun i => (unitMonomial α x i : K)) ↔
      ∃ p ∈ executableTorusCatalogue pb c a α, (fun i => (x i : K)) ∈ p.points := by
  unfold executableTorusCatalogue
  dsimp only
  rw [← unionLabelCatalogue_exact pb c hc α (retainedLabels (presentationRoots pb c) a) Prod.fst
    (fun L i => presentedUnit pb c (L.2 i)) (fun L _ i => presentedUnit_torsion pb c hc (L.2 i)) x]
  constructor <;> rintro ⟨l,hl,h⟩ <;> refine ⟨l,hl,fun i => ?_⟩
  · apply Units.ext
    exact h i
  · exact congrArg (fun u : Kˣ => (u : K)) (h i)

#print axioms mem_presentationRoots
#print axioms executableTorusCatalogue_exact
end Nightfall.Flagship

namespace Nightfall.Flagship
variable {K I H J : Type} [Field K] [DecidableEq K]
  [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] [Fintype J]

theorem binomialLocus_pullback (T : Finset K) (a : J → I → K) (v : I → K)
    (e : H ≃ I) (h : binomialLocus T a v) :
    binomialLocus T (fun j i => a j (e i)) (v ∘ e) := by
  rcases h with ⟨l,hl,hv⟩
  let w : (H → H) × (H → T) :=
    (fun i => e.symm (l.1 (e i)),fun i => l.2 (e i))
  refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · intro j k
    have hh := (Finset.mem_filter.mp hl).2 j (e k)
    simp only [Finset.sum_filter] at hh ⊢
    let F (i : I) := if l.1 i = e k then a j i * (l.2 i : K) else 0
    calc
      _ = ∑ i : H, F (e i) := by
        apply Finset.sum_congr rfl
        intro i _
        have he : w.1 i = k ↔ l.1 (e i) = e k := e.symm_apply_eq
        simp [he, F, w]
      _ = _ := (e.sum_comp F).trans hh
  · intro i
    simpa [w, Function.comp_def] using hv (e i)

theorem binomialLocus_reindex (T : Finset K) (a : J → I → K) (v : I → K)
    (e : H ≃ I) :
    binomialLocus T (fun j i => a j (e i)) (v ∘ e) ↔ binomialLocus T a v := by
  constructor
  · intro h
    simpa [Function.comp_def] using binomialLocus_pullback T _ _ e.symm h
  · exact binomialLocus_pullback T a v e

#print axioms binomialLocus_reindex
end Nightfall.Flagship
