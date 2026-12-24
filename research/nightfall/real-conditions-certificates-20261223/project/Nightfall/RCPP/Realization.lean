import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Abel

/-!
# The realization exact sequence (RCPP Section 5)

For a feature map `φ : X → V` and sets `A, B ⊆ X`, the *linear obstruction*
`(span φ(A) ∩ span φ(B)) / span φ(A ∩ B)` is isomorphic to the space of relations among
`φ(A ∪ B)` modulo the relations internal to `A` and to `B`:
`Ob_φ(A, B) ≅ N(A ∪ B) / (N(A) + N(B))`, where `N(S)` is the kernel of the realization map
`K^{(S)} → V`. No code, edit arrangement or moment tensor is used.
-/

open Finsupp Submodule

namespace Nightfall.RCPP

variable {K X V : Type*} [Field K] [AddCommGroup V] [Module K V] (φ : X → V)

/-- Signed realizations of `S`. -/
noncomputable def Lin (S : Set X) : Submodule K V := span K (φ '' S)

/-- Relations among `φ(S)`: finitely supported weights on `S` with zero realization. -/
noncomputable def Rel (S : Set X) : Submodule K (X →₀ K) :=
  supported K K S ⊓ LinearMap.ker (linearCombination K φ)

theorem mem_Lin_of_supported {S : Set X} {u : X →₀ K} (hu : u ∈ supported K K S) :
    linearCombination K φ u ∈ Lin (K := K) φ S := by
  rw [Lin, span_image_eq_map_linearCombination]
  exact mem_map_of_mem hu

/-- The left part of a relation, realized. -/
noncomputable def cut (A : Set X) : (X →₀ K) →ₗ[K] V := by
  classical
  exact (linearCombination K φ).comp ((supported K K A).subtype.comp (restrictDom K K A))

theorem cut_apply (A : Set X) (n : X →₀ K) [DecidablePred (· ∈ A)] :
    cut φ A n = linearCombination K φ (n.filter (· ∈ A)) := by
  classical
  simp only [cut, LinearMap.comp_apply, Submodule.subtype_apply, restrictDom_apply]
  congr

theorem filter_mem_supported (A : Set X) (n : X →₀ K) [DecidablePred (· ∈ A)] :
    n.filter (· ∈ A) ∈ supported K K A :=
  (mem_supported' K _).2 fun _ hx => Finsupp.filter_apply_neg (· ∈ A) n hx

theorem filter_not_mem_supported {A B : Set X} {n : X →₀ K} [DecidablePred (· ∈ A)]
    (hn : n ∈ supported K K (A ∪ B)) : n.filter (fun x => x ∉ A) ∈ supported K K B := by
  rw [mem_supported'] at hn ⊢
  intro x hx
  by_cases hA : x ∈ A
  · exact Finsupp.filter_apply_neg _ n (not_not.mpr hA)
  · rw [Finsupp.filter_apply_pos _ n hA]
    exact hn x (fun h => hx (h.resolve_left hA))

theorem filter_add_filter_not (A : Set X) (n : X →₀ K) [DecidablePred (· ∈ A)] :
    n.filter (· ∈ A) + n.filter (fun x => x ∉ A) = n :=
  Finsupp.filter_add_filter_not n (· ∈ A)

/-- (1) A relation on `A ∪ B` cuts to a common realization. -/
theorem cut_mem {A B : Set X} {n : X →₀ K} (hn : n ∈ Rel (K := K) φ (A ∪ B)) :
    cut φ A n ∈ Lin (K := K) φ A ⊓ Lin φ B := by
  classical
  obtain ⟨hs, hk⟩ := Submodule.mem_inf.mp hn
  rw [LinearMap.mem_ker] at hk
  rw [cut_apply]
  refine Submodule.mem_inf.mpr ⟨mem_Lin_of_supported φ (filter_mem_supported A n), ?_⟩
  have h : linearCombination K φ (n.filter (· ∈ A)) =
      -linearCombination K φ (n.filter (fun x => x ∉ A)) := by
    rw [eq_neg_iff_add_eq_zero, ← map_add, filter_add_filter_not, hk]
  rw [h]
  exact neg_mem (mem_Lin_of_supported φ (filter_not_mem_supported hs))

/-- (2) Every common realization comes from a relation, up to `Lin (A ∩ B)`. -/
theorem exists_cut {A B : Set X} {y : V} (hy : y ∈ Lin (K := K) φ A ⊓ Lin φ B) :
    ∃ n ∈ Rel (K := K) φ (A ∪ B), y - cut φ A n ∈ Lin (K := K) φ (A ∩ B) := by
  classical
  obtain ⟨hyA, hyB⟩ := Submodule.mem_inf.mp hy
  rw [Lin, span_image_eq_map_linearCombination] at hyA hyB
  obtain ⟨u, hu, rfl⟩ := hyA
  obtain ⟨v, hv, hv'⟩ := hyB
  have hu : u ∈ supported K K A := hu
  have hv : v ∈ supported K K B := hv
  refine ⟨u - v, Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
  · exact sub_mem (supported_mono Set.subset_union_left hu)
      (supported_mono Set.subset_union_right hv)
  · rw [LinearMap.mem_ker, map_sub, hv', sub_self]
  · rw [cut_apply]
    have hfu : u.filter (· ∈ A) = u := by
      ext x
      by_cases hx : x ∈ A
      · rw [Finsupp.filter_apply_pos _ _ hx]
      · rw [Finsupp.filter_apply_neg _ _ hx]
        exact ((mem_supported' K u).1 hu x hx).symm
    have hfv : v.filter (· ∈ A) ∈ supported K K (A ∩ B) := by
      rw [supported_inter]
      exact Submodule.mem_inf.mpr ⟨filter_mem_supported A v, by
        rw [mem_supported'] at hv ⊢
        intro x hx
        by_cases hA : x ∈ A
        · rw [Finsupp.filter_apply_pos _ _ hA]; exact hv x hx
        · exact Finsupp.filter_apply_neg _ _ hA⟩
    rw [Finsupp.filter_sub, map_sub, hfu, sub_sub_cancel]
    exact mem_Lin_of_supported φ hfv

/-- (3) The kernel: a relation cuts into `Lin (A ∩ B)` iff it is a sum of internal relations. -/
theorem cut_mem_inter_iff {A B : Set X} {n : X →₀ K} (hn : n ∈ Rel (K := K) φ (A ∪ B)) :
    cut φ A n ∈ Lin (K := K) φ (A ∩ B) ↔ n ∈ Rel (K := K) φ A ⊔ Rel φ B := by
  classical
  obtain ⟨hs, hk⟩ := Submodule.mem_inf.mp hn
  rw [LinearMap.mem_ker] at hk
  rw [cut_apply]
  constructor
  · intro h
    rw [Lin, span_image_eq_map_linearCombination] at h
    obtain ⟨w, hw, hw'⟩ := h
    have hw : w ∈ supported K K (A ∩ B) := hw
    rw [supported_inter] at hw
    obtain ⟨hw1, hw2⟩ := Submodule.mem_inf.mp hw
    refine mem_sup.mpr ⟨n.filter (· ∈ A) - w, Submodule.mem_inf.mpr ⟨?_, ?_⟩,
      n.filter (fun x => x ∉ A) + w, Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
    · exact sub_mem (filter_mem_supported A n) hw1
    · rw [LinearMap.mem_ker, map_sub, hw', sub_self]
    · exact add_mem (filter_not_mem_supported hs) hw2
    · rw [LinearMap.mem_ker, map_add, hw']
      have := congrArg (linearCombination K φ) (filter_add_filter_not A n)
      rw [map_add, hk] at this
      rw [add_comm]; exact this
    · rw [sub_add_add_cancel, filter_add_filter_not]
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp h
    obtain ⟨haS, haK⟩ := Submodule.mem_inf.mp ha
    obtain ⟨hbS, hbK⟩ := Submodule.mem_inf.mp hb
    rw [LinearMap.mem_ker] at haK hbK
    have hfa : a.filter (· ∈ A) = a := by
      ext x
      by_cases hx : x ∈ A
      · rw [Finsupp.filter_apply_pos _ _ hx]
      · rw [Finsupp.filter_apply_neg _ _ hx]
        exact ((mem_supported' K a).1 haS x hx).symm
    rw [Finsupp.filter_add, map_add, hfa, haK, zero_add]
    apply mem_Lin_of_supported
    rw [supported_inter]
    exact Submodule.mem_inf.mpr ⟨filter_mem_supported A b, by
      rw [mem_supported'] at hbS ⊢
      intro x hx
      by_cases hA : x ∈ A
      · rw [Finsupp.filter_apply_pos _ _ hA]; exact hbS x hx
      · exact Finsupp.filter_apply_neg _ _ hA⟩

/-- The comparison map `N(A ∪ B) → (Lin A ⊓ Lin B) / Lin (A ∩ B)`. -/
noncomputable def obstructionMap (A B : Set X) :
    Rel (K := K) φ (A ∪ B) →ₗ[K]
      (↥(Lin (K := K) φ A ⊓ Lin φ B) ⧸ (Lin (K := K) φ (A ∩ B)).comap
        (Lin (K := K) φ A ⊓ Lin φ B).subtype) :=
  ((Lin (K := K) φ (A ∩ B)).comap (Lin (K := K) φ A ⊓ Lin φ B).subtype).mkQ.comp
    (LinearMap.codRestrict _ ((cut φ A).comp (Rel (K := K) φ (A ∪ B)).subtype)
      fun n => cut_mem φ n.2)

theorem obstructionMap_surjective (A B : Set X) :
    Function.Surjective (obstructionMap (K := K) φ A B) := by
  intro q
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨n, hn, hdiff⟩ := exists_cut φ y.2
  refine ⟨⟨n, hn⟩, ?_⟩
  simp only [obstructionMap, LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [Submodule.Quotient.eq]
  rw [Submodule.mem_comap, Submodule.subtype_apply, AddSubgroupClass.coe_sub,
    LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply]
  rw [← neg_sub]
  exact neg_mem hdiff

/-- **Realization exact sequence.** The comparison map from relations on `A ∪ B` onto
`Ob_φ(A, B)` is surjective (`obstructionMap_surjective`) with kernel `N(A) + N(B)`, so
`Ob_φ(A, B) ≅ N(A ∪ B) / (N(A) + N(B))`. -/
theorem ker_obstructionMap (A B : Set X) :
    LinearMap.ker (obstructionMap (K := K) φ A B) =
      (Rel (K := K) φ A ⊔ Rel φ B).comap (Rel (K := K) φ (A ∪ B)).subtype := by
  ext ⟨n, hn⟩
  simp only [LinearMap.mem_ker, obstructionMap, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
    LinearMap.codRestrict_apply]
  exact cut_mem_inter_iff φ hn

end Nightfall.RCPP
