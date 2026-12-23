import DSStatements

namespace Nightfall.DistanceSaturation

open Nightfall.GBC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mem_supp (x : Word ι) (i : ι) : i ∈ diffSites x 0 ↔ x i ≠ 0 := by
  simp [diffSites]

theorem wt_pos {x : Word ι} (h : x ≠ 0) : 0 < wt x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.card_pos.mpr ⟨i, (mem_supp x i).mpr hi⟩

theorem ne_zero_of_wt {x : Word ι} (h : wt x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h (by simp [wt, diffSites])

theorem minDist_le {C : Code ι} {c : Word ι} (hc : c ∈ C) (h0 : c ≠ 0) :
    minDist C ≤ wt c :=
  Nat.sInf_le ⟨c, hc, h0, rfl⟩

theorem exists_minWord {C : Code ι} (h : C ≠ ⊥) : ∃ c, IsMinWord C c := by
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hne : {w | ∃ c ∈ C, c ≠ 0 ∧ wt c = w}.Nonempty := ⟨wt b, b, hb, hb0, rfl⟩
  obtain ⟨c, hc, hc0, hw⟩ := Nat.sInf_mem hne
  exact ⟨c, hc, hc0, hw⟩

theorem minDist_pos {C : Code ι} (h : C ≠ ⊥) : 0 < minDist C := by
  obtain ⟨c, _, h0, hw⟩ := exists_minWord h
  rw [← hw]
  exact wt_pos h0

theorem diffSites_eq_supp_sub (x y : Word ι) : diffSites x y = diffSites (x - y) 0 := by
  ext i
  simp [diffSites, sub_eq_zero]

end Nightfall.DistanceSaturation
