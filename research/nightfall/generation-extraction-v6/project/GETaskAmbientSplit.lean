import GEQuantumSliceOptimum

namespace Nightfall.GEv6
open Finset
open Nightfall.GEv6.SliceCircuit
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- The direct sum is not an assumption on the task. Choose any
complement of the given subspace and use addition as the ambient map. -/
theorem task_subspace_has_additive_split (W : Submodule (ZMod 2) V) :
    ∃ (U : Submodule (ZMod 2) V) (e : (W × U) ≃+ V),
      ∀ w u, e (w,u) = (w : V) + (u : V) := by
  obtain ⟨U,hU⟩ := W.exists_isCompl
  let f : (W × U) →ₗ[ZMod 2] V := W.subtype.coprod U.subtype
  have hf (x : W × U) : f x = (x.1 : V) + (x.2 : V) := rfl
  have hinj : Function.Injective f := by
    intro x y h
    rw [hf,hf] at h
    have he : (x.1 : V) - (y.1 : V) = (y.2 : V) - (x.2 : V) := by
      exact (sub_eq_sub_iff_add_eq_add).2 (by simpa [add_comm] using h)
    have hz : (x.1 : V) - (y.1 : V) ∈ W ⊓ U :=
      ⟨W.sub_mem x.1.property y.1.property,he.symm ▸ U.sub_mem y.2.property x.2.property⟩
    have hb : W ⊓ U = ⊥ := hU.disjoint.eq_bot
    rw [hb] at hz
    have hz0 : (x.1 : V) - (y.1 : V) = 0 := Submodule.mem_bot.mp hz
    have hw : x.1 = y.1 := Subtype.ext (sub_eq_zero.mp hz0)
    have hu : x.2 = y.2 := Subtype.ext (sub_eq_zero.mp (he.symm.trans hz0)).symm
    exact Prod.ext hw hu
  have hsurj : Function.Surjective f := by
    intro x
    have hx : x ∈ W ⊔ U := by rw [hU.sup_eq_top]; trivial
    obtain ⟨w,hw,u,hu,rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨w,hw⟩,⟨u,hu⟩),rfl⟩
  exact ⟨U,(LinearEquiv.ofBijective f ⟨hinj,hsurj⟩).toAddEquiv,fun w u => hf (w,u)⟩

section Arithmetic
variable [Fintype V] [DecidableEq V]
variable {W U A : Type} [AddCommGroup W] [AddCommGroup U]
variable [Fintype W] [Fintype U] [Fintype A] [DecidableEq W] [DecidableEq U] [DecidableEq A]

def ambientQueryBall (label : A → V) (t : ℕ) : Finset V :=
  univ.image (fun path : Fin t → A => ∑ j, label (path j))

theorem mapped_query_ball_eq (e : (W × U) ≃+ V)
    (label : A → V) (t : ℕ) :
    (queryBall (fun a => e.symm (label a)) t).image e = ambientQueryBall label t := by
  classical
  ext x
  simp only [queryBall, ambientQueryBall, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b,⟨a,rfl⟩,rfl⟩
    exact ⟨a,by simp [pathFrequency,map_sum]⟩
  · rintro ⟨a,rfl⟩
    refine ⟨pathFrequency (fun a => e.symm (label a)) a,⟨a,rfl⟩,?_⟩
    simp [pathFrequency,map_sum]

/-- Every task slice is the intersection with the corresponding
affine coset in the unsplit ambient code. -/
theorem task_slice_mem_iff_ambient (e : (W × U) ≃+ V)
    (label : A → V) (t : ℕ) (w : W) (u : U) :
    w ∈ taskSlice (queryBall (fun a => e.symm (label a)) t) u ↔
      e (w,u) ∈ ambientQueryBall label t := by
  rw [← mapped_query_ball_eq e label t]
  simp [taskSlice]

end Arithmetic
end
end Nightfall.GEv6
