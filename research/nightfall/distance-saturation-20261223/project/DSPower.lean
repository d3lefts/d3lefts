import DSPowerStatements
import DSReindex
import DSOrder

/-! The `L`-fold form of DS(c), by induction on the number of factors. -/
namespace Nightfall.DistanceSaturation

open Nightfall.GBC

/-- Split off the first site. -/
def consE {L : ℕ} (ι : Fin (L + 1) → Type) :
    (ι 0 × ∀ i : Fin L, ι i.succ) ≃ ∀ i, ι i where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv := by
    rintro ⟨a, b⟩
    rfl
  right_inv f := Fin.cons_self_tail f

theorem piCode_succ {L : ℕ} {ι : Fin (L + 1) → Type} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (C : ∀ i, Code (ι i)) :
    piCode C = reCode (consE ι) (tensorCode (C 0) (piCode fun i : Fin L => C i.succ)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    show (fun p : ι 0 × ∀ i : Fin L, ι i.succ => prodPi u (consE ι p)) ∈
      tensorCode (C 0) (piCode fun i : Fin L => C i.succ)
    have e : (fun p : ι 0 × ∀ i : Fin L, ι i.succ => prodPi u (consE ι p)) =
        prodWord (u 0) (prodPi fun i : Fin L => u i.succ) := by
      funext p
      show ∏ i, u i (consE ι p i) = u 0 p.1 * ∏ i : Fin L, u i.succ (p.2 i)
      rw [Fin.prod_univ_succ]
      rfl
    rw [e]
    exact prodWord_mem (hu 0) (Submodule.subset_span ⟨_, fun i => hu i.succ, rfl⟩)
  · intro y hy
    have hgen : ∀ x ∈ {w : Word (ι 0 × ∀ i : Fin L, ι i.succ) | ∃ u ∈ C 0,
        ∃ v ∈ piCode (fun i : Fin L => C i.succ), prodWord u v = w},
        (fun k => x ((consE ι).symm k)) ∈ (piCode C : Set (Word (∀ i, ι i))) := by
      rintro _ ⟨u, hu, v, hv, rfl⟩
      let T : Word (∀ i : Fin L, ι i.succ) →ₗ[ZMod 2] Word (∀ i, ι i) :=
        (LinearMap.funLeft (ZMod 2) (ZMod 2) (consE ι).symm).comp (prodL u)
      have hle : piCode (fun i : Fin L => C i.succ) ≤ (piCode C).comap T := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨us, hus, rfl⟩
        have hmem : ∀ i, (Fin.cons u us : ∀ i, Word (ι i)) i ∈ C i := by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact hu
          · exact hus j
        refine Submodule.subset_span ⟨Fin.cons u us, hmem, ?_⟩
        funext f
        show ∏ i, (Fin.cons u us : ∀ i, Word (ι i)) i (f i) =
          u (f 0) * ∏ i : Fin L, us i (f i.succ)
        rw [Fin.prod_univ_succ]
        rfl
      exact hle hv
    have h : y ∈ Submodule.span (ZMod 2) (piCode C : Set (Word (∀ i, ι i))) :=
      span_push (consE ι) hgen hy
    rwa [Submodule.span_eq] at h

section Zero
variable {ι : Fin 0 → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]

theorem word_zero_eq (x : Word (∀ i, ι i)) (hx : x ≠ 0) : x = fun _ => 1 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
  funext q
  rw [Subsingleton.elim q p]
  exact zmod2_eq_one _ hp

theorem wt_zero_word (x : Word (∀ i, ι i)) (hx : x ≠ 0) : wt x = 1 := by
  have h : wt x ≤ Fintype.card (∀ i, ι i) := Finset.card_le_univ _
  have h1 : Fintype.card (∀ i, ι i) = 1 := Fintype.card_unique
  have h2 := wt_pos hx
  omega

theorem one_mem_zero (C : ∀ i, Code (ι i)) : (fun _ => 1) ∈ piCode C :=
  Submodule.subset_span ⟨fun i => i.elim0, fun i => i.elim0, by
    funext p
    simp [prodPi]⟩

theorem piCode_zero_facts (C : ∀ i, Code (ι i)) :
    DistanceSaturated (piCode C) ∧ minDist (piCode C) = 1 ∧ dualOrder (piCode C) = 0 := by
  have hone : (fun _ => 1 : Word (∀ i, ι i)) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h fun i => i.elim0)
  have hbot : piCode C ≠ ⊥ := fun h =>
    hone ((Submodule.mem_bot (ZMod 2)).mp (h ▸ one_mem_zero C))
  obtain ⟨g, hg⟩ := exists_minWord hbot
  have hd : minDist (piCode C) = 1 := by
    rw [← hg.2.2]
    exact wt_zero_word g hg.2.1
  refine ⟨⟨hbot, le_antisymm (Submodule.span_le.mpr fun w hw => hw.1) ?_, ?_⟩, hd, ?_⟩
  · intro w hw
    by_cases h0 : w = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨hw, h0, by rw [hd]; exact wt_zero_word w h0⟩
  · intro a ha c _ hc
    refine ⟨fun i => i.elim0, ?_, ?_⟩
    · rw [word_zero_eq a ha.2.1]
      exact one_ne_zero
    · rw [word_zero_eq c hc]
      exact one_ne_zero
  · refine Nat.le_zero.mp (Nat.sInf_le
      (le_antisymm (Submodule.span_le.mpr fun v hv => hv.1) ?_))
    intro v hv
    by_cases h0 : v = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · exfalso
      have h := hv _ (one_mem_zero C)
      rw [word_zero_eq v h0, Fintype.sum_unique] at h
      exact one_ne_zero ((mul_one (1 : ZMod 2)).symm.trans h)

end Zero

theorem piSaturated : claimPiSaturated := by
  intro L
  induction L with
  | zero =>
    intro ι _ _ C _
    obtain ⟨h1, h2, h3⟩ := piCode_zero_facts C
    exact ⟨h1, by rw [h2]; rfl, fun m _ => by rw [h3]; exact Nat.zero_le m⟩
  | succ L ih =>
    intro ι _ _ C hC
    obtain ⟨h1, h2, h3⟩ := ih (fun i => ι i.succ) (fun i => C i.succ) (fun i => hC i.succ)
    rw [piCode_succ]
    refine ⟨saturated_reCode _ (saturated_tensor (hC 0) h1), ?_, fun m hm => ?_⟩
    · rw [minDist_reCode, minDist_tensor (hC 0).nontrivial h1.nontrivial, h2,
        Fin.prod_univ_succ]
    · exact (dualOrder_reCode_le _ _).trans ((dualOrder_tensor _ _).trans
        (max_le (hm 0) (h3 m fun i => hm i.succ)))

theorem piOrder : claimPiOrder := by
  intro L ι _ _ C hC hle
  obtain ⟨hs, hd, hD⟩ := piSaturated L ι C hC
  have hm : max (dualOrder (piCode C)) (minDist (piCode C)) = ∏ i, minDist (C i) := by
    rw [hd]
    exact max_eq_right (hD _ hle)
  exact ⟨(worstOrder_eq hs).trans hm, (cliffordOrder_eq hs).trans hm⟩

end Nightfall.DistanceSaturation
