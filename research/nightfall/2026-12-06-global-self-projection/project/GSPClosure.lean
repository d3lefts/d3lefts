import GSPLinear
import GSPQuotient

namespace Nightfall.GSP.Linear

open scoped BigOperators

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]

abbrev DualTuple (K : Type) [Field K] (X : I → Type)
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] :=
  (i : I) → Submodule K (X i →ₗ[K] K)

/-- The manuscript's least block row closure, for an arbitrary admitted
family of original linear modes. No basis or encoder is an input. -/
def Admissible {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (V : DualTuple K X) : Prop :=
  (∀ i, C i ≤ V i) ∧
  (∀ a i j (f : X i →ₗ[K] K), f ∈ V i → f.comp (M a i j) ∈ V j)

noncomputable def leastRows {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i) :
    DualTuple K X :=
  fun i => sInf {U : Submodule K (X i →ₗ[K] K) |
    ∃ V : DualTuple K X, Admissible C M V ∧ V i = U}

theorem leastRows_mem {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (i : I) (f : X i →ₗ[K] K) :
    f ∈ leastRows C M i ↔ ∀ V, Admissible C M V → f ∈ V i := by
  classical
  unfold leastRows
  rw [Submodule.mem_sInf]
  constructor
  · intro h V hV
    exact h (V i) ⟨V,hV,rfl⟩
  · intro h U hU
    obtain ⟨V,hV,rfl⟩ := hU
    exact h V hV

theorem leastRows_admissible {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i) :
    Admissible C M (leastRows C M) := by
  constructor
  · intro i f hf
    exact (leastRows_mem C M i f).mpr (fun V hV => hV.1 i hf)
  · intro a i j f hf
    apply (leastRows_mem C M j (f.comp (M a i j))).mpr
    intro V hV
    exact hV.2 a i j f ((leastRows_mem C M i f).mp hf V hV)

theorem leastRows_le {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (V : DualTuple K X) (hV : Admissible C M V) :
    ∀ i, leastRows C M i ≤ V i := by
  intro i f hf
  exact (leastRows_mem C M i f).mp hf V hV

def networkStep {A : Type}
    (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) (a : A) (x : Plant X) : Plant X :=
  fun i => (∑ j, M a i j (x j)) + offset a i

/-- Surjective local initial encoding and exact encoded-state dynamics.
Records are specified by their complete row spaces C. -/
def Encodes {A : Type} {Z : I → Type} (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X)
    (e : (i : I) → X i → Z i) : Prop :=
  (∀ i, Function.Surjective (e i)) ∧
  (∀ i (f : X i →ₗ[K] K), f ∈ C i → FiberConstant (e i) f) ∧
  (∀ a x y, (∀ i, e i (x i)=e i (y i)) →
    ∀ i, e i (networkStep M offset a x i)=e i (networkStep M offset a y i))

theorem networkStep_single {A : Type}
    (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) (a : A) (i j : I) (u : X j) :
    networkStep M offset a (Function.update (0 : Plant X) j u) i =
      M a i j u + offset a i := by
  classical
  unfold networkStep
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro l hl hne
    simp [Function.update_of_ne hne]
  · simp

/-- Converse for arbitrary nonlinear local encoders: their fiber dual
tuple contains the actual least closure of every admitted mode. -/
theorem encoder_contains_leastRows {A : Type} {Z : I → Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) (e : (i : I) → X i → Z i)
    (he : Encodes C M offset e) :
    ∀ i, leastRows C M i ≤ fiberDual (e i) := by
  apply leastRows_le C M
  constructor
  · exact he.2.1
  · intro a i j f hf
    apply pullback_fiber (M a i j) (e j) (e i) (offset a i) f hf
    intro u v huv
    have h := he.2.2 a (Function.update (0 : Plant X) j u)
      (Function.update (0 : Plant X) j v) (by
        intro l
        by_cases hl : l=j
        · subst l
          simpa using huv
        · simp [Function.update_of_ne hl]) i
    simpa only [networkStep_single] using h

/-- Annihilator of the actual row subspace, defined by evaluation, rather
than a dimension number stipulated to equal the minimum. -/
def nullRows {Y : Type} [AddCommGroup Y] [Module K Y]
    (V : Submodule K (Y →ₗ[K] K)) : Submodule K Y where
  carrier := {x | ∀ f ∈ V, f x=0}
  zero_mem' := by intro f hf; simp
  add_mem' := by intro x y hx hy f hf; simp [hx f hf,hy f hf]
  smul_mem' := by intro a x hx f hf; simp [hx f hf]

def rowEvalMap {Y : Type} [AddCommGroup Y] [Module K Y]
    (V : Submodule K (Y →ₗ[K] K)) : Y →ₗ[K] (V →ₗ[K] K) where
  toFun x :=
    { toFun := fun f => f.val x
      map_add' := by intro f g; rfl
      map_smul' := by intro a f; rfl }
  map_add' := by intro x y; ext f; simp
  map_smul' := by intro a x; ext f; simp

theorem rowEvalMap_ker {Y : Type} [AddCommGroup Y] [Module K Y]
    (V : Submodule K (Y →ₗ[K] K)) :
    LinearMap.ker (rowEvalMap V) = nullRows V := by
  ext x
  change rowEvalMap V x = 0 ↔ ∀ f ∈ V, f x=0
  constructor
  · intro h f hf
    have he := DFunLike.congr_fun h ⟨f,hf⟩
    exact he
  · intro h
    ext f
    exact h f.val f.property

/-- Surjectivity of evaluation onto the dual of a finite-dimensional
subspace of the full dual: extend the functional, then use biduality.
This is the linear algebra used for the exact q^v cardinality. -/
theorem rowEvalMap_surjective {Y : Type} [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] (V : Submodule K (Y →ₗ[K] K)) :
    Function.Surjective (rowEvalMap V) := by
  classical
  intro g
  have he : ∃ h : (Y →ₗ[K] K) →ₗ[K] K,
      h.comp V.subtype = g := by
    exact?
  obtain ⟨h,hh⟩ := he
  have hb : ∃ x : Y, ∀ f : Y →ₗ[K] K, f x = h f := by
    refine ⟨(Module.evalEquiv K Y).symm h, ?_⟩
    intro f
    exact Module.apply_evalEquiv_symm_apply K Y f h
  obtain ⟨x,hx⟩ := hb
  refine ⟨x,?_⟩
  ext f
  exact (hx f.val).trans (DFunLike.congr_fun hh f)

theorem rowEvalMap_fiber {Y Z : Type} [AddCommGroup Y] [Module K Y]
    (V : Submodule K (Y →ₗ[K] K)) (e : Y → Z)
    (hV : V ≤ fiberDual e) :
    ∀ x y, e x=e y → rowEvalMap V x=rowEvalMap V y := by
  intro x y h
  ext f
  exact hV f.property x y h

/-- Exact per-node dimension lower bound in alphabet form. Field size is
card K; v is the dimension of the actual least row closure. -/
theorem strong_alphabet_lower {A : Type} {Z : I → Type}
    [Fintype K] [∀ i, FiniteDimensional K (X i)] [∀ i, Fintype (Z i)]
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) (e : (i : I) → X i → Z i)
    (he : Encodes C M offset e) (i : I) :
    Fintype.card K ^ Module.finrank K (leastRows C M i) ≤ Fintype.card (Z i) := by
  classical
  let V := leastRows C M i
  let B := rowEvalMap V
  have hb : Function.Surjective B := rowEvalMap_surjective V
  let r : Z i → X i := fun z => Classical.choose (he.1 i z)
  have hr : ∀ z, e i (r z)=z := fun z => Classical.choose_spec (he.1 i z)
  have hf : Function.Surjective (fun z => B (r z)) := by
    intro y
    obtain ⟨x,rfl⟩ := hb y
    exact ⟨e i x,rowEvalMap_fiber V (e i) (encoder_contains_leastRows C M offset e he i)
      _ _ (hr _)⟩
  letI : FiniteDimensional K (X i) := inferInstance
  letI : FiniteDimensional K (Module.Dual K (X i)) := inferInstance
  letI : FiniteDimensional K V := by
    dsimp [V]
    infer_instance
  letI : Module.Free K V := by
    dsimp [V]
    infer_instance
  let b := Module.finBasis K V
  let equiv := b.dualBasis.equivFun.toEquiv
  letI : Fintype (V →ₗ[K] K) := Fintype.ofEquiv _ equiv.symm
  have hc := Fintype.card_le_of_surjective _ hf
  have hd : Fintype.card (V →ₗ[K] K) =
      Fintype.card K ^ Module.finrank K V := by
    rw [Fintype.card_congr equiv, Fintype.card_fun, Fintype.card_fin]
  rw [hd] at hc
  exact hc

/-- Local reduced transition is the dual of a single block pullback.
This has exactly the stipulated original graph, including zero blocks. -/
def blockReduced {A : Type}
    (M : A → (i j : I) → X j →ₗ[K] X i) (V : DualTuple K X)
    (h : ∀ a i j (f : X i →ₗ[K] K), f ∈ V i → f.comp (M a i j) ∈ V j)
    (a : A) (i j : I) : (V j →ₗ[K] K) →ₗ[K] (V i →ₗ[K] K) where
  toFun z :=
    { toFun := fun f => z ⟨f.val.comp (M a i j),h a i j f.val f.property⟩
      map_add' := by
         intro f g
         rw [← map_add]
         congr 1
         apply Subtype.ext
         simp [LinearMap.add_comp]
      map_smul' := by
         intro c f
         change _ = c • _
         rw [← map_smul]
         congr 1
         apply Subtype.ext
         simp [LinearMap.smul_comp] }
  map_add' := by intro z w; ext f; rfl
  map_smul' := by intro c z; ext f; rfl

theorem blockReduced_eval {A : Type}
    (M : A → (i j : I) → X j →ₗ[K] X i) (V : DualTuple K X)
    (h : ∀ a i j (f : X i →ₗ[K] K), f ∈ V i → f.comp (M a i j) ∈ V j)
    (a : A) (i j : I) (x : X j) :
    blockReduced M V h a i j (rowEvalMap (V j) x) =
      rowEvalMap (V i) (M a i j x) := by
  ext f
  rfl

theorem strong_linear_attainment {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) [∀ i, FiniteDimensional K (X i)] :
    Encodes C M offset (fun i => rowEvalMap (leastRows C M i)) := by
  let V := leastRows C M
  have hV := leastRows_admissible C M
  refine ⟨fun i => rowEvalMap_surjective (V i),?_,?_⟩
  · intro i f hf x y h
    have he := DFunLike.congr_fun h ⟨f,hV.1 i hf⟩
    exact he
  · intro a x y h i
    simp only [networkStep,map_add,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [← blockReduced_eval M V hV.2 a i j (x j),
      ← blockReduced_eval M V hV.2 a i j (y j)]
    exact congrArg (blockReduced M V hV.2 a i j) (h j)

end Nightfall.GSP.Linear
