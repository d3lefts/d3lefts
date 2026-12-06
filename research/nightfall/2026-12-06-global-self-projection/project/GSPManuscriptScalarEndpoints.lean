import GSPManuscriptScalarStatements

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GSP.Scalar Nightfall.GSP.Predictive
noncomputable section

section GroupClosure
variable {K J G A B : Type} [Field K] [Fintype G] [DecidableEq G]

theorem groupedSpace_closed (C : Submodule K (J → K))
    (M : A → (J → K) →ₗ[K] (J → K)) (group : J → G) :
    closedFamily C M (groupedSpace C M group) ∧
      ∀ g v, v ∈ groupedSpace C M group → projection group g v ∈ groupedSpace C M group := by
  classical
  have hm (v : J → K) : v ∈ groupedSpace C M group ↔
      ∀ U, (closedFamily C M U ∧ ∀ g w, w∈U → projection group g w∈U) → v∈U := by
    unfold groupedSpace
    rw [Submodule.mem_sInf]
    rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v hv
    exact (hm v).mpr (fun U hU => hU.1.1 hv)
  · intro a v hv
    exact (hm _).mpr (fun U hU => hU.1.2 a v ((hm v).mp hv U hU))
  · intro g v hv
    exact (hm _).mpr (fun U hU => hU.2 g v ((hm v).mp hv U hU))

/-- This compares the full projector closure with the genuinely
separate grouped coupling closure, not with a renamed copy of itself. -/
theorem grouped_parts_least (C : Submodule K (J → K))
    (M : A → (J → K) →ₗ[K] (J → K)) (group : J → G) :
    IsLeast {V | GroupAdmissible C M group V}
      (groupedPart group (groupedSpace C M group)) := by
  classical
  let W := groupedSpace C M group
  have hW := groupedSpace_closed C M group
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro g v hv
      exact hv.2
    · intro g v hv
      exact ⟨hW.2 g v (hW.1.1 hv),projection_supported group g v⟩
    · intro a g h v hv
      exact ⟨hW.2 h (M a v) (hW.1.2 a v hv.1),projection_supported group h (M a v)⟩
  · intro V hV
    let U : Submodule K (J → K) := ⨆ g, V g
    have hP : ∀ h, U ≤ Submodule.comap (projectionLinear group h) (V h) := by
      intro h
      apply iSup_le
      intro g v hv
      change projection group h v ∈ V h
      by_cases he : h=g
      · subst g
        rw [projection_self group h v (hV.1 h hv)]
        exact hv
      · rw [projection_other group h g he v (hV.1 g hv)]
        exact (V h).zero_mem
    have hU : closedFamily C M U ∧
        ∀ g v, v∈U → projection group g v∈U := by
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro v hv
        rw [←projection_sum group v]
        exact U.sum_mem (fun g _ => (le_iSup V g) (hV.2.1 g v hv))
      · intro a v hv
        have hmap : U ≤ Submodule.comap (M a) U := by
          apply iSup_le
          intro g w hw
          change M a w ∈ U
          rw [←projection_sum group (M a w)]
          exact U.sum_mem (fun h _ => (le_iSup V h) (hV.2.2 a g h w hw))
        exact hmap hv
      · intro g v hv
        exact (le_iSup V g) (hP g hv)
    have hle : W≤U := by
      unfold W groupedSpace
      exact sInf_le hU
    intro g v hv
    have hp : projection group g v∈V g := hP g (hle hv.1)
    rw [projection_self group g v hv.2] at hp
    exact hp

end GroupClosure

theorem scalar_architecture_42 : ScalarArchitecture42 := by
  classical
  intro K J G A B _ _ _ _ _ C M group lam sep
  dsimp only
  have he := exact_intervention_architecture C M group lam sep
  have hr : Module.finrank K (scalarSpace C M group lam) =
      ∑ g,Module.finrank K (groupedPart group (scalarSpace C M group lam) g) := by
    rw [he]
    exact grouped_rank group _ (groupedSpace_closed C M group).2
  refine ⟨he,?_,hr,?_⟩
  · rw [he]
    exact grouped_parts_least C M group
  · rw [dual_card (K:=K) (Y:=↥(scalarSpace C M group lam)),hr]

section Collision
variable {K : Type} [Field K]

def collisionRow : (Fin 3 → K) →ₗ[K] (Fin 3 → K) where
  toFun v j := if j=0 then v j else v j+v 0
  map_add' := by
    intro v w
    funext j
    by_cases hj : j=0 <;> simp [hj,Pi.add_apply] <;> ring
  map_smul' := by
    intro a v
    funext j
    by_cases hj : j=0 <;> simp [hj,Pi.smul_apply,smul_eq_mul] <;> ring

def collisionRowInv (v : Fin 3 → K) (j : Fin 3) : K :=
  if j=0 then v j else v j-v 0

theorem collisionRow_bijective : Function.Bijective (collisionRow (K:=K)) := by
  have hl : Function.LeftInverse (collisionRowInv (K:=K)) (collisionRow (K:=K)) := by
    intro v
    funext j
    by_cases hj : j=0 <;> simp [collisionRow,collisionRowInv,hj]
  have hr : Function.RightInverse (collisionRowInv (K:=K)) (collisionRow (K:=K)) := by
    intro v
    funext j
    by_cases hj : j=0 <;> simp [collisionRow,collisionRowInv,hj]
  exact ⟨hl.injective,hr.surjective⟩

def equalArms : Submodule K (Fin 3 → K) where
  carrier := {v | v 1 = v 2}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change x 1=x 2 at hx
    change y 1=y 2 at hy
    change x 1+y 1=x 2+y 2
    rw [hx,hy]
  smul_mem' := by
    intro a x hx
    change x 1=x 2 at hx
    change a*x 1=a*x 2
    rw [hx]

/-- A collision is witnessed by an actual reversible three-coordinate
linear system, with the first two coordinates owned by one node and
the third by the other. All remaining nodes are inert. -/
theorem colliding_signatures_fail {Node Mode : Type} [Fintype Node] [DecidableEq Node]
    (lam : Mode → Node → K) (x y : Node) (hxy : x≠y)
    (hcol : ∀ b,lam b x=lam b y) :
    ¬ UniversalScalarActivation lam := by
  classical
  intro hu
  let owner : Fin 3 → Node := fun j => if j=2 then y else x
  let e0 : Fin 3 → K := fun j => if j=0 then 1 else 0
  let C : Submodule K (Fin 3 → K) := Submodule.span K {e0}
  let M : Unit → (Fin 3 → K) →ₗ[K] (Fin 3 → K) := fun _ => collisionRow
  have hC : C≤equalArms := by
    apply Submodule.span_le.mpr
    intro v hv
    have he : v=e0 := Set.mem_singleton_iff.mp hv
    subst v
    change e0 1=e0 2
    simp [e0]
  have hM : ∀ a v,v∈equalArms (K:=K) → M a v∈equalArms := by
    intro a v hv
    change v 1=v 2 at hv
    change collisionRow v 1=collisionRow v 2
    simp [collisionRow,hv]
  have hD : ∀ b v,v∈equalArms (K:=K) →
      diagonal owner lam b v∈equalArms := by
    intro b v hv
    change v 1=v 2 at hv
    change lam b (owner 1)*v 1=lam b (owner 2)*v 2
    simp [owner,hv,hcol b]
  have hsub : scalarSpace C M owner lam≤equalArms := by
    unfold scalarSpace
    exact sInf_le (show closedFamily C M equalArms ∧
      ∀ b v,v∈equalArms → diagonal owner lam b v∈equalArms from ⟨⟨hC,hM⟩,hD⟩)
  have he : scalarSpace C M owner lam=groupedSpace C M owner :=
    hu (Fin 3) Unit owner C M (fun _ => collisionRow_bijective)
  have hg := groupedSpace_closed C M owner
  have h0 : e0∈groupedSpace C M owner :=
    hg.1.1 (Submodule.subset_span (by simp : e0∈({e0} : Set (Fin 3 → K))))
  have hp := hg.2 x (M () e0) (hg.1.2 () e0 h0)
  have hb : projection owner x (M () e0)∈equalArms (K:=K) := hsub (he.symm ▸ hp)
  change projection owner x (M () e0) 1=projection owner x (M () e0) 2 at hb
  have h1 : projection owner x (M () e0) 1=1 := by
    simp [projection,owner,M,collisionRow,e0]
  have h2 : projection owner x (M () e0) 2=0 := by
    simp [projection,owner,M,collisionRow,e0,Ne.symm hxy]
  rw [h1,h2] at hb
  exact one_ne_zero hb

end Collision

theorem universal_iff_signature {K Node Mode : Type} [Field K] [Fintype Node]
    [DecidableEq Node] (lam : Mode → Node → K) :
    UniversalScalarActivation lam ↔ Function.Injective (fun i b => lam b i) := by
  classical
  constructor
  · intro h i j he
    by_contra hn
    exact colliding_signatures_fail lam i j hn (fun b => congrFun he b) h
  · intro h J A _ owner C M hM
    apply exact_intervention_architecture C M owner lam
    intro i j hn
    by_contra hs
    push_neg at hs
    exact hn (h (funext hs))

theorem nonzero_diagonal_bijective {K J Node Mode : Type} [Field K]
    (owner : J → Node) (lam : Mode → Node → K) (b : Mode)
    (hn : ∀ i,lam b i≠0) : Function.Bijective (diagonal owner lam b) := by
  let inv : (J → K) → (J → K) := fun v j => (lam b (owner j))⁻¹*v j
  have hl : Function.LeftInverse inv (diagonal owner lam b) := by
    intro v
    funext j
    simp [inv,diagonal,←mul_assoc,hn]
  have hr : Function.RightInverse inv (diagonal owner lam b) := by
    intro v
    funext j
    simp [inv,diagonal,←mul_assoc,hn]
  exact ⟨hl.injective,hr.surjective⟩

theorem universal_scalar_43 : UniversalScalar43 := by
  classical
  intro K Node Mode _ _ _ _ _
  let NZ := {x : K // x≠0}
  have hcard : Fintype.card NZ=Fintype.card K-1 := by
    simpa [NZ] using (Fintype.card_subtype_compl (p:=fun x : K => x=0))
  have hrev : (∃ lam : Mode → Node → K, (∀ b i,lam b i≠0) ∧ UniversalScalarActivation lam) ↔
      Fintype.card Node≤(Fintype.card K-1)^Fintype.card Mode := by
    constructor
    · rintro ⟨lam,hn,hu⟩
      let f : Node → Mode → NZ := fun i b => ⟨lam b i,hn b i⟩
      have hf : Function.Injective f := by
        intro i j he
        apply (universal_iff_signature lam).mp hu
        funext b
        exact congrArg Subtype.val (congrFun he b)
      have hc := (signature_count (Node:=Node) (Alphabet:=NZ) (Mode:=Mode)).mp ⟨f,hf⟩
      simpa only [hcard] using hc
    · intro h
      have hc : Fintype.card Node≤Fintype.card NZ^Fintype.card Mode := by
        rw [hcard]
        exact h
      obtain ⟨f,hf⟩ := (signature_count (Node:=Node) (Alphabet:=NZ) (Mode:=Mode)).mpr hc
      refine ⟨fun b i => (f i b).val,fun b i => (f i b).property,
        (universal_iff_signature _).mpr ?_⟩
      intro i j he
      apply hf
      funext b
      exact Subtype.ext (congrFun he b)
  refine ⟨universal_iff_signature,?_,hrev,?_,?_⟩
  · constructor
    · rintro ⟨lam,hu⟩
      exact (signature_count (Node:=Node) (Alphabet:=K) (Mode:=Mode)).mp
        ⟨_,(universal_iff_signature lam).mp hu⟩
    · intro h
      obtain ⟨f,hf⟩ := (signature_count (Node:=Node) (Alphabet:=K) (Mode:=Mode)).mpr h
      exact ⟨fun b i=>f i b,(universal_iff_signature _).mpr hf⟩
  · intro hq hn h
    have hb := hrev.mp h
    rw [hq] at hb
    norm_num at hb
    omega
  · intro lam hn J owner b
    exact nonzero_diagonal_bijective owner lam b (hn b)

end
end Nightfall.GSP.Manuscript
