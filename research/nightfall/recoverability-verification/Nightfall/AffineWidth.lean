import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace Nightfall.Recoverability
open AffineMap

variable {K M I J : Type*} [Field K] [Infinite K] [AddCommGroup M] [Module K M]

/-- Finite noncoverage on any nonempty set closed under affine lines.
    Each excluded affine equality must be nontrivial on that set. -/
theorem finite_affine_noncoverage (A : Set M)
    (hn : A.Nonempty)
    (ha : ∀ x ∈ A, ∀ y ∈ A, ∀ t : K, lineMap x y t ∈ A)
    (f : I → M →ᵃ[K] K) (S : Finset I)
    (hf : ∀ i ∈ S, ∃ x ∈ A, f i x ≠ 0) :
    ∃ x ∈ A, ∀ i ∈ S, f i x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => obtain ⟨x,hx⟩ := hn; exact ⟨x,hx,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨x,hx,hx'⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    obtain ⟨y,hy,hy'⟩ := hf i (Finset.mem_insert_self _ _)
    let bad := (insert i S).image (fun j => -(f j x)/(f j y-f j x))
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨lineMap x y t,ha x hx y hy t,?_⟩
    intro j hj hz
    have hne : f j x ≠ 0 ∨ f j y ≠ 0 := by
      rcases Finset.mem_insert.mp hj with rfl|hj'
      · exact Or.inr hy'
      · exact Or.inl (hx' j hj')
    rw [apply_lineMap, lineMap_apply_ring'] at hz
    by_cases heq : f j y = f j x
    · simp [heq] at hz
      exact hne.elim (fun h => h hz) (fun h => h (heq.trans hz))
    · have hd : f j y-f j x ≠ 0 := sub_ne_zero.mpr heq
      have ht' : t = -(f j x)/(f j y-f j x) := by
        apply (eq_div_iff hd).mpr
        linear_combination hz
      exact ht (Finset.mem_image.mpr ⟨j,hj,ht'.symm⟩)

/-- A nonempty affine equality fiber covered by finitely many clauses
    is contained in one full clause, not just their union. -/
theorem affine_finite_clause_cover [Fintype I]
    (A : Set M)
    (hn : A.Nonempty)
    (ha : ∀ x ∈ A, ∀ y ∈ A, ∀ t : K, lineMap x y t ∈ A)
    (f : I → J → M →ᵃ[K] K)
    (hc : ∀ x ∈ A, ∃ i, ∀ j, f i j x = 0) :
    ∃ i, ∀ x ∈ A, ∀ j, f i j x = 0 := by
  classical
  by_contra! h
  choose x hx j hj using h
  obtain ⟨z,hz,hzero⟩ := finite_affine_noncoverage A hn ha
    (fun i => f i (j i)) Finset.univ (fun i _ => ⟨x i,hx i,hj i⟩)
  obtain ⟨i,hi⟩ := hc z hz
  exact hzero i (Finset.mem_univ i) (hi (j i))

/-- The accepting leaf of an affine equality decision tree has an
    affine equality fiber A and a finite list of nonzero exclusions.
    The whole equality fiber lies in a single arrangement clause. -/
theorem affine_accepting_leaf_label {L : Type*} [Fintype I] [Fintype L]
    (A : Set M) (hn : A.Nonempty)
    (ha : ∀ x ∈ A, ∀ y ∈ A, ∀ t : K, lineMap x y t ∈ A)
    (f : I → J → M →ᵃ[K] K) (g : L → M →ᵃ[K] K)
    (hg : ∀ l, ∃ x ∈ A, g l x ≠ 0)
    (hc : ∀ x ∈ A, (∀ l, g l x ≠ 0) → ∃ i, ∀ j, f i j x = 0) :
    ∃ i, ∀ x ∈ A, ∀ j, f i j x = 0 := by
  classical
  by_contra! h
  choose x hx j hj using h
  let Q : I ⊕ L → M →ᵃ[K] K := Sum.elim (fun i => f i (j i)) g
  have hQ : ∀ i ∈ (Finset.univ : Finset (I ⊕ L)), ∃ x ∈ A, Q i x ≠ 0 := by
    intro i _
    cases i with
    | inl i => exact ⟨x i,hx i,hj i⟩
    | inr l => exact hg l
  obtain ⟨z,hz,hz'⟩ := finite_affine_noncoverage A hn ha Q Finset.univ hQ
  obtain ⟨i,hi⟩ := hc z hz (fun l => hz' (.inr l) (Finset.mem_univ _))
  exact hz' (.inl i) (Finset.mem_univ _) (hi (j i))

/-- A finite intersection of affine equality observations is closed
    under affine lines; hence the preceding lemma applies directly. -/
theorem affine_equality_fiber_closed {L : Type*}
    (g : L → M →ᵃ[K] K) :
    ∀ x ∈ {z | ∀ l, g l z = 0}, ∀ y ∈ {z | ∀ l, g l z = 0},
      ∀ t : K, lineMap x y t ∈ {z | ∀ l, g l z = 0} := by
  intro x hx y hy t l
  rw [apply_lineMap, hx l, hy l, lineMap_same_apply]

/-- A finite alternative affine clause representation must contain
    each irredundant component itself. Empty clauses are harmless. -/
theorem affine_component_recovered {Q H : Type*} [Fintype I] [Fintype Q]
    (f : I → J → M →ᵃ[K] K) (g : Q → H → M →ᵃ[K] K)
    (hn : ∀ i, ∃ x, ∀ j, f i j x = 0)
    (hirr : ∀ i i', (∀ x, (∀ j, f i j x = 0) →
       ∀ j, f i' j x = 0) → i = i')
    (heq : ∀ x, (∃ i, ∀ j, f i j x = 0) ↔ (∃ q, ∀ h, g q h x = 0)) :
    ∀ i, ∃ q, ∀ x, (∀ j, f i j x = 0) ↔ (∀ h, g q h x = 0) := by
  intro i
  let A := {x | ∀ j, f i j x = 0}
  have hnA : A.Nonempty := hn i
  obtain ⟨q,hq⟩ := affine_finite_clause_cover A hnA
    (affine_equality_fiber_closed (f i)) g
    (fun x hx => (heq x).mp ⟨i,hx⟩)
  let B := {x | ∀ h, g q h x = 0}
  have hnB : B.Nonempty := by
    obtain ⟨x,hx⟩ := hnA
    exact ⟨x,hq x hx⟩
  obtain ⟨i',hi'⟩ := affine_finite_clause_cover B hnB
    (affine_equality_fiber_closed (g q)) f
    (fun x hx => (heq x).mpr ⟨q,hx⟩)
  have hieq : i=i' := hirr i i' (fun x hx => hi' x (hq x hx))
  subst i'
  exact ⟨q,fun x => ⟨hq x,hi' x⟩⟩

def affineLinearRows (f : I → M →ᵃ[K] K) : M →ₗ[K] (I → K) :=
  LinearMap.pi (fun i => (f i).linear)

/-- A representation of a nonempty affine component by a conjunction
    cannot use fewer equations than the rank of the component's
    defining linear parts. -/
theorem affine_clause_rank_lower {H : Type*} [Fintype I] [Fintype H]
    [Module.Finite K M]
    (f : I → M →ᵃ[K] K) (g : H → M →ᵃ[K] K)
    (hn : ∃ x, ∀ i, f i x = 0)
    (heq : ∀ x, (∀ i, f i x = 0) ↔ (∀ h, g h x = 0)) :
    Module.finrank K (LinearMap.range (affineLinearRows f)) ≤ Fintype.card H := by
  classical
  obtain ⟨x,hx⟩ := hn
  have hgx := (heq x).mp hx
  let F := affineLinearRows f
  let G := affineLinearRows g
  have hker : LinearMap.ker G ≤ LinearMap.ker F := by
    intro v hv
    have hv' : ∀ h, (g h).linear v = 0 := by
      intro h
      exact congrFun (LinearMap.mem_ker.mp hv) h
    have hgv : ∀ h, g h (v+ᵥx) = 0 := by
      intro h
      rw [AffineMap.map_vadd, hv' h,hgx h]
      simp
    have hfv := (heq (v+ᵥx)).mpr hgv
    apply LinearMap.mem_ker.mpr
    funext i
    change (f i).linear v = 0
    have he := hfv i
    rw [AffineMap.map_vadd,hx i] at he
    simpa using he
  have hd := Submodule.finrank_mono hker
  have hF := F.finrank_range_add_finrank_ker
  have hG := G.finrank_range_add_finrank_ker
  have hbound : Module.finrank K (LinearMap.range G) ≤ Fintype.card H := by
    simpa [Module.finrank_pi] using
      (LinearMap.finrank_le_finrank_of_injective (LinearMap.range G).subtype_injective)
  change Module.finrank K (LinearMap.range F) ≤ Fintype.card H
  omega

/-- Uniform width lower bound in any finite clause representation of
    the same arrangement. The original components are irredundant. -/
theorem affine_arrangement_width_lower {Q H : Type*}
    [Fintype I] [Fintype J] [Fintype Q] [Fintype H] [Module.Finite K M]
    (f : I → J → M →ᵃ[K] K) (g : Q → H → M →ᵃ[K] K)
    (hn : ∀ i, ∃ x, ∀ j, f i j x = 0)
    (hirr : ∀ i i', (∀ x, (∀ j, f i j x = 0) →
       ∀ j, f i' j x = 0) → i = i')
    (heq : ∀ x, (∃ i, ∀ j, f i j x = 0) ↔ (∃ q, ∀ h, g q h x = 0)) :
    ∀ i, Module.finrank K (LinearMap.range (affineLinearRows (f i))) ≤ Fintype.card H := by
  intro i
  obtain ⟨q,hq⟩ := affine_component_recovered f g hn hirr heq i
  exact affine_clause_rank_lower (f i) (g q) (hn i) hq

/-- Matching component upper bound: take coordinates of the range of
    the defining linear system, translated by a feasible base point. -/
theorem affine_clause_rank_upper [Fintype I] [Module.Finite K M]
    (f : I → M →ᵃ[K] K)
    (hn : ∃ x, ∀ i, f i x = 0) :
    ∃ g : Fin (Module.finrank K (LinearMap.range (affineLinearRows f))) → M →ᵃ[K] K,
      ∀ y, (∀ i, f i y = 0) ↔ ∀ j, g j y = 0 := by
  classical
  obtain ⟨x,hx⟩ := hn
  let F := affineLinearRows f
  let e := (Module.finBasis K (LinearMap.range F)).equivFun
  let L := e.toLinearMap.comp F.rangeRestrict
  let g := fun i => ((LinearMap.proj i).comp L).toAffineMap - AffineMap.const K M (L x i)
  refine ⟨g,fun y => ?_⟩
  have hxy : (∀ i, f i y = 0) ↔ F y = F x := by
    constructor
    · intro hy
      funext i
      change (f i).linear y = (f i).linear x
      have hf := congrFun (f i).decomp' y
      have hg := congrFun (f i).decomp' x
      rw [Pi.sub_apply,hy i] at hf
      rw [Pi.sub_apply,hx i] at hg
      exact hf.trans hg.symm
    · intro h i
      have hs : (f i).linear y = (f i).linear x := congrFun h i
      have hf := congrFun (f i).decomp y
      have hg := congrFun (f i).decomp x
      rw [Pi.add_apply] at hf hg
      rw [hf,hs, ←hg,hx i]
  have hL : L y = L x ↔ F y = F x := by
    constructor
    · intro h
      have he : F.rangeRestrict y = F.rangeRestrict x := e.injective h
      exact congrArg Subtype.val he
    · intro h
      exact congrArg e (Subtype.ext h)
  rw [hxy,←hL]
  constructor
  · intro h j
    change L y j - L x j = 0
    rw [h,sub_self]
  · intro h
    funext j
    exact sub_eq_zero.mp (h j)

/-- Exact width characterization, in the padded clause model.
    Arbitrarily many alternative clauses cannot improve the lower
    bound (affine_arrangement_width_lower). -/
theorem affine_arrangement_width_iff [Fintype I] [Fintype J] [Module.Finite K M]
    (f : I → J → M →ᵃ[K] K)
    (hn : ∀ i, ∃ x, ∀ j, f i j x = 0)
    (hirr : ∀ i i', (∀ x, (∀ j, f i j x = 0) →
       ∀ j, f i' j x = 0) → i = i') (m : ℕ) :
    (∃ g : I → Fin m → M →ᵃ[K] K,
      ∀ x, (∃ i, ∀ j, f i j x = 0) ↔ (∃ q, ∀ h, g q h x = 0)) ↔
    ∀ i, Module.finrank K (LinearMap.range (affineLinearRows (f i))) ≤ m := by
  classical
  constructor
  · rintro ⟨g,hg⟩
    simpa using affine_arrangement_width_lower f g hn hirr hg
  · intro h
    choose g hg using (fun i => affine_clause_rank_upper (f i) (hn i))
    let r := fun i => Module.finrank K (LinearMap.range (affineLinearRows (f i)))
    let G : I → Fin m → M →ᵃ[K] K :=
      fun i j => if hj : j.val < r i then g i ⟨j.val,hj⟩ else 0
    have hG (i : I) (x : M) : (∀ j, g i j x = 0) ↔ ∀ j, G i j x = 0 := by
      constructor
      · intro hz j
        by_cases hj : j.val < r i
        · simp [G,hj,hz]
        · simp [G,hj]
      · intro hz j
        have hj : j.val < m := j.isLt.trans_le (h i)
        have he := hz ⟨j.val,hj⟩
        simpa [G,show j.val < r i from j.isLt] using he
    exact ⟨G,fun x => exists_congr (fun i => (hg i x).trans (hG i x))⟩

end Nightfall.Recoverability
