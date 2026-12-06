import GSPManuscriptStatementsD

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GSP.Linear Nightfall.GSP.Predictive
open Nightfall.GEv6 Nightfall.GSP.Information
noncomputable section

theorem finite_vector_card {K V : Type} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    Nat.card V = Fintype.card K ^ Module.finrank K V := by
  classical
  let e := (Module.finBasis K V).equivFun
  rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]

theorem edge_capacity_32 : EdgeCapacity32 := by
  classical
  intro K I _ _ _ _ X _ _ _ M C off
  dsimp only
  let T := fun (_ : Unit) => M
  let b := fun (_ : Unit) => off
  let V := leastRows C T
  let D := fun i j => (rowEvalMap (V i)).comp (M i j)
  have hcard (i j : I) : Nat.card (LinearMap.range (D i j)) =
      Fintype.card K ^ Module.finrank K (LinearMap.range (D i j)) := by
    letI : FiniteDimensional K (X j) := inferInstance
    exact finite_vector_card (K := K) (V := ↥(LinearMap.range (D i j)))
  refine ⟨?_,hcard,?_⟩
  · intro Z e he W _ send recv hp i j hji
    let msg := fun x : X j => send () i j (e j x)
    have hf : ∀ x y,msg x=msg y → D i j x=D i j y := by
      intro x y h
      let p := Function.update (0 : Plant X) j x
      let q := Function.update (0 : Plant X) j y
      have hi : e i (p i)=e i (q i) := by simp [p,q,Function.update_of_ne (Ne.symm hji)]
      have hm : (fun l => send () i l (e l (p l))) =
          (fun l => send () i l (e l (q l))) := by
        funext l
        by_cases hl : l=j
        · subst l; simpa [p,q,msg] using h
        · simp [p,q,Function.update_of_ne hl]
      have hn : e i (networkStep T b () p i)=e i (networkStep T b () q i) := by
        rw [←hp,←hp,hi,hm]
      have hh := rowEvalMap_fiber (V i) (e i)
        (encoder_contains_leastRows C T b e he i) _ _ hn
      change rowEvalMap (V i) (networkStep T b () p i) =
        rowEvalMap (V i) (networkStep T b () q i) at hh
      rw [networkStep_single,networkStep_single,map_add,map_add] at hh
      exact add_right_cancel hh
    -- Use the image of the actual messages, so no surjectivity
    -- hypothesis on the advertised message alphabet is required.
    let R := Set.range msg
    let φ : R → LinearMap.range (D i j) := fun z =>
      ⟨D i j (Classical.choose z.property),⟨_,rfl⟩⟩
    have hs : Function.Surjective φ := by
      intro w
      obtain ⟨x,hx⟩ := w.property
      let z : R := ⟨msg x,⟨x,rfl⟩⟩
      refine ⟨z,?_⟩
      apply Subtype.ext
      exact (hf _ _ (Classical.choose_spec z.property)).trans hx
    have hc := Nat.card_le_card_of_surjective φ hs
    rw [hcard] at hc
    have hr : Nat.card R ≤ Fintype.card (W i j) := by
      rw [←Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    exact hc.trans hr
  · let rep : (i : I) → (V i →ₗ[K] K) → X i :=
      fun i z => Classical.choose (rowEvalMap_surjective (V i) z)
    have hr : ∀ i z,rowEvalMap (V i) (rep i z)=z :=
      fun i z => Classical.choose_spec (rowEvalMap_surjective (V i) z)
    let send : Unit → (i j : I) → (V j →ₗ[K] K) → LinearMap.range (D i j) :=
      fun _ i j z => ⟨D i j (rep j z),⟨rep j z,rfl⟩⟩
    let recv : Unit → (i : I) → (V i →ₗ[K] K) →
        ((j : I) → LinearMap.range (D i j)) → (V i →ₗ[K] K) :=
      fun _ i _ m => (∑ j,(m j).val)+rowEvalMap (V i) (off i)
    refine ⟨send,recv,?_,?_⟩
    · intro a i x
      change (∑ j, D i j (rep j (rowEvalMap (V j) (x j))))+
        rowEvalMap (V i) (off i) = rowEvalMap (V i) (networkStep T b a x i)
      simp only [networkStep,map_add,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      change rowEvalMap (V i) (M i j (rep j (rowEvalMap (V j) (x j)))) =
        rowEvalMap (V i) (M i j (x j))
      rw [←blockReduced_eval T V (leastRows_admissible C T).2 a i j,
        ←blockReduced_eval T V (leastRows_admissible C T).2 a i j,hr]
    · intro i j h
      rw [hcard,h,pow_zero]

open Nightfall.GSP.Refinement

theorem fiber_mass_from_push {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Z]
    (f : Y → Z) (hs : Function.Surjective f)
    (T : Set Y) [DecidablePred (· ∈ T)] (hT : Saturated (fun x y => f x=f y) T)
    (p : Y → ℝ) :
    mass p T = ∑ z, if Classical.choose (hs z)∈T then sliceMass f p z else 0 := by
  classical
  let r := fun z => Classical.choose (hs z)
  have hr : ∀ z,f (r z)=z := fun z => Classical.choose_spec (hs z)
  have ht : ∀ y, r (f y)∈T ↔ y∈T := fun y => hT _ _ (hr _)
  calc
    mass p T = ∑ y,p y*(if r (f y)∈T then 1 else 0) := by
      unfold mass
      apply Finset.sum_congr rfl
      intro y hy
      by_cases h : y∈T <;> simp [h,ht]
    _ = ∑ z,sliceMass f p z*(if r z∈T then 1 else 0) :=
      (ProductKernel.push_expectation f p (fun z => if r z∈T then (1:ℝ) else 0)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z hz
      change sliceMass f p z * (if r z∈T then 1 else 0) =
        (if r z∈T then sliceMass f p z else 0)
      split_ifs <;> simp

theorem push_eq_slice {Y Z : Type} [Fintype Y] [DecidableEq Z]
    (f : Y → Z) (p : Y → ℝ) (z : Z) : push f p z=sliceMass f p z := by
  classical
  unfold push mass sliceMass
  apply Finset.sum_congr rfl
  intro y hy
  by_cases h : f y=z <;> simp [h]

theorem stochastic_minimum_61 : StochasticMinimum61 := by
  classical
  intro I A _ _ S O _ _ K out N hn ht hg
  obtain ⟨n,hfix⟩ := refinement_stabilizes K out
  let R := iter (O := Unit) K out n
  let hR := iter_equivalent K out n
  let Q := fun i => Quotient (localSetoid R hR i)
  let e := label R hR
  have hstable : Stable K R := (fixed_iff_stable K R).mp hfix
  have hmax : ∀ P,Refines P (recordRel out) → Stable K P → Refines P R :=
    fun P hp hs => stable_refines_iter K out P hp hs n
  refine ⟨n,hfix,hmax,?_⟩
  intro _ _
  constructor
  · have hs : ∀ i (z : Q i), ∃ x : S i,e i x=z := by
      intro i z
      induction z using Quotient.inductionOn with
      | _ x => exact ⟨x,rfl⟩
    choose r hr using hs
    let p := fun a i (z : Plant Q) => sliceMass (e i) (K a i (ProductKernel.representative r z))
    refine ⟨r,hr,?_,?_,?_,?_,?_⟩
    · intro i x
      exact iter_refines_record K out n i _ _ (Quotient.exact (hr i (e i x)))
    · intro a i z u
      exact slice_nonneg _ _ (hn a i _) u
    · intro a i z
      rw [slice_mass_total,ht]
    · intro a i z z' hh
      have he := hg a i (ProductKernel.representative r z)
        (ProductKernel.representative r z') (fun j hj => congrArg (r j) (hh j hj))
      change sliceMass (e i) (K a i (ProductKernel.representative r z)) =
        sliceMass (e i) (K a i (ProductKernel.representative r z'))
      rw [he]
    · intro a x
      change sliceMass (ProductKernel.encode e) (ProductKernel.joint K a x)=_
      rw [show sliceMass (ProductKernel.encode e) (ProductKernel.joint K a x) =
          prodMass (fun i => sliceMass (e i) (K a i x)) from separate_label_law _ _]
      congr 1
      funext i z
      change sliceMass (e i) (K a i x) z =
        sliceMass (e i) (K a i (ProductKernel.representative r (ProductKernel.encode e x))) z
      rw [←push_eq_slice,←push_eq_slice]
      exact push_class_congr K R hR hstable a i x
        (ProductKernel.representative r (ProductKernel.encode e x))
        (fun j => (hr j (e j (x j))).symm) z
  · intro Z _ _ f hs hout hpush i
    let P : Relations S := fun j x y => f j x=f j y
    have hp : Refines P (recordRel out) := hout
    have hP : Stable K P := by
      intro a j l u v huv b T hT
      have he : ∀ k,f k (Function.update b l u k)=f k (Function.update b l v k) := by
        intro k
        by_cases hk : k=l
        · subst k; simpa using huv
        · simp [Function.update_of_ne hk]
      have hh := hpush a _ _ he j
      rw [fiber_mass_from_push (f j) (hs j) T hT,
        fiber_mass_from_push (f j) (hs j) T hT,hh]
    exact quotient_card_lower R hR f hs (hmax P hp hP) i

end
end Nightfall.GSP.Manuscript
