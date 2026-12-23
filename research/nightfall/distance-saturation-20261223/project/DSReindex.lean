import DSDual

/-! Distance, saturation and dual order do not depend on the names of the sites. -/
namespace Nightfall.DistanceSaturation

open Nightfall.GBC

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Rename sites: `y` is a word iff `y ∘ e` is a word of `C`. -/
def reCode (e : ι ≃ κ) (C : Code ι) : Code κ :=
  C.comap (LinearMap.funLeft (ZMod 2) (ZMod 2) e)

theorem mem_reCode (e : ι ≃ κ) (C : Code ι) (y : Word κ) :
    y ∈ reCode e C ↔ (fun i => y (e i)) ∈ C := Iff.rfl

theorem push_mem (e : ι ≃ κ) {C : Code ι} {x : Word ι} (hx : x ∈ C) :
    (fun k => x (e.symm k)) ∈ reCode e C := by
  rw [mem_reCode]
  simpa using hx

theorem wt_pull (e : ι ≃ κ) (y : Word κ) : wt (fun i => y (e i)) = wt y := by
  rw [wt_eq_sum, wt_eq_sum]
  exact Equiv.sum_comp e (fun k => if y k ≠ 0 then 1 else 0)

theorem wt_push (e : ι ≃ κ) (x : Word ι) : wt (fun k => x (e.symm k)) = wt x :=
  wt_pull e.symm x

theorem pull_ne_zero (e : ι ≃ κ) {y : Word κ} (hy : y ≠ 0) : (fun i => y (e i)) ≠ 0 := by
  apply ne_zero_of_wt
  rw [wt_pull]
  exact (wt_pos hy).ne'

theorem push_ne_zero (e : ι ≃ κ) {x : Word ι} (hx : x ≠ 0) :
    (fun k => x (e.symm k)) ≠ 0 := pull_ne_zero e.symm hx

theorem minDist_reCode (e : ι ≃ κ) (C : Code ι) : minDist (reCode e C) = minDist C := by
  unfold minDist
  congr 1
  ext w
  constructor
  · rintro ⟨y, hy, hy0, hw⟩
    exact ⟨_, hy, pull_ne_zero e hy0, (wt_pull e y).trans hw⟩
  · rintro ⟨x, hx, hx0, hw⟩
    exact ⟨_, push_mem e hx, push_ne_zero e hx0, (wt_push e x).trans hw⟩

theorem isMinWord_push (e : ι ≃ κ) {C : Code ι} {x : Word ι} (hx : IsMinWord C x) :
    IsMinWord (reCode e C) (fun k => x (e.symm k)) :=
  ⟨push_mem e hx.1, push_ne_zero e hx.2.1, by
    rw [wt_push, minDist_reCode]
    exact hx.2.2⟩

theorem isMinWord_pull (e : ι ≃ κ) {C : Code ι} {y : Word κ}
    (hy : IsMinWord (reCode e C) y) : IsMinWord C (fun i => y (e i)) :=
  ⟨hy.1, pull_ne_zero e hy.2.1, by
    rw [wt_pull, hy.2.2, minDist_reCode]⟩

/-- A span on one set of sites transports to the other. -/
theorem span_push (e : ι ≃ κ) {S : Set (Word ι)} {T : Set (Word κ)}
    (hST : ∀ x ∈ S, (fun k => x (e.symm k)) ∈ T) {y : Word κ}
    (hy : (fun i => y (e i)) ∈ Submodule.span (ZMod 2) S) :
    y ∈ Submodule.span (ZMod 2) T := by
  have hle : Submodule.span (ZMod 2) S ≤ (Submodule.span (ZMod 2) T).comap
      (LinearMap.funLeft (ZMod 2) (ZMod 2) e.symm) :=
    Submodule.span_le.mpr fun x hx => Submodule.subset_span (hST x hx)
  have h : (fun k => y (e (e.symm k))) ∈ Submodule.span (ZMod 2) T := hle hy
  simpa using h

theorem saturated_reCode (e : ι ≃ κ) {C : Code ι} (hC : DistanceSaturated C) :
    DistanceSaturated (reCode e C) := by
  refine ⟨?_, le_antisymm (Submodule.span_le.mpr fun y hy => hy.1) ?_, ?_⟩
  · obtain ⟨x, hx, hx0, _⟩ := exists_minWord hC.nontrivial
    intro h
    exact push_ne_zero e hx0 ((Submodule.mem_bot (ZMod 2)).mp (h ▸ push_mem e hx))
  · intro y hy
    refine span_push e (S := {c | IsMinWord C c}) (fun x hx => isMinWord_push e hx) ?_
    rw [hC.minWords_span]
    exact hy
  · intro g hg c hc hc0
    obtain ⟨i, h1, h2⟩ := hC.minWords_meet _ (isMinWord_pull e hg) _ hc
      (pull_ne_zero e hc0)
    exact ⟨e i, h1, h2⟩

theorem mem_dual_reCode (e : ι ≃ κ) (C : Code ι) (y : Word κ) :
    y ∈ dualCode (reCode e C) ↔ (fun i => y (e i)) ∈ dualCode C := by
  constructor
  · intro hy c hc
    have h := hy _ (push_mem e hc)
    rw [← Equiv.sum_comp e] at h
    simpa using h
  · intro hy d hd
    rw [← Equiv.sum_comp e]
    exact hy _ hd

theorem dualOrder_reCode_le (e : ι ≃ κ) (C : Code ι) :
    dualOrder (reCode e C) ≤ dualOrder C := by
  refine Nat.sInf_le (le_antisymm (Submodule.span_le.mpr fun v hv => hv.1) ?_)
  intro y hy
  refine span_push e (S := {v | v ∈ dualCode C ∧ wt v ≤ dualOrder C}) ?_ ?_
  · intro x hx
    refine ⟨(mem_dual_reCode e C _).mpr ?_, (wt_push e x).le.trans hx.2⟩
    simpa using hx.1
  · rw [dualOrder_spec]
    exact (mem_dual_reCode e C y).mp hy

end Nightfall.DistanceSaturation
