import VolumeII.Cuts
namespace VolumeII.Cuts
open Finset
abbrev Plan := List (Fin 3 × L)
def omitPhase (a : Fin 3) (w : Plan) : W := (w.filter fun p => p.1 != a).map Prod.snd
def robust (z : ℕ) (w : Plan) := ∀ a, Safe (z+1) (omitPhase a w)
def labels (w : Plan) := w.map Prod.snd

theorem lengths (w : Plan) :
    (omitPhase 0 w).length + (omitPhase 1 w).length + (omitPhase 2 w).length = 2*w.length := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    fin_cases a <;> simp [List.filter_cons,omitPhase] at * <;> omega

theorem counts (w : Plan) (i : L) :
    (omitPhase 0 w).count i + (omitPhase 1 w).count i + (omitPhase 2 w).count i =
    2 * (labels w).count i := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    fin_cases a <;> simp [List.filter_cons,omitPhase,labels,List.count_cons] at * <;> omega

theorem basic {z : ℕ} {w : Plan} (hz : z ≤ 4) (h : robust z w) :
    3*(8+7*z) ≤ 2*w.length := by
  have b := lengths w
  have a := retained (h 0) (by omega)
  have c := retained (h 1) (by omega)
  have d := retained (h 2) (by omega)
  omega

theorem lower_by_label (w : Plan) (n : ℕ) (h : ∀ i, n ≤ (labels w).count i) :
    8*n ≤ w.length := by
  have a := sum_le_sum (s := univ) (fun i _ => h i)
  rw [total] at a
  simpa [L,labels] using a

theorem stationary {w : Plan} (h : robust 0 w) : 16 ≤ w.length := by
  refine lower_by_label w 2 (fun i => ?_)
  have seen (a : Fin 3) : 0 < (omitPhase a w).count i := by
    obtain ⟨v,m,f⟩ := (interval_test (by decide : 0+1 ≤ 5)).mp (h a)
      [omitPhase a w] (by simp) (by simp)
    simp at m
    exact List.count_pos_iff.mpr (m ▸ f i)
  have := counts w i
  have := seen 0
  have := seen 1
  have := seen 2
  omega

/-- At 33 calls each length-22 projection has three complete windows.
Hence one label can occur at most 9 times in total across the projections.
Every original occurrence contributes twice, so at most 4 calls per label. -/
theorem two_changes {w : Plan} (h : robust 2 w) : 34 ≤ w.length := by
  by_contra! small
  have a := retained (h 0) (by decide)
  have b := retained (h 1) (by decide)
  have c := retained (h 2) (by decide)
  have d := lengths w
  have lim (i : L) : (labels w).count i ≤ 4 := by
    have := tight_three (h 0) (by omega) i
    have := tight_three (h 1) (by omega) i
    have := tight_three (h 2) (by omega) i
    have := counts w i
    omega
  have s := sum_le_sum (s := univ) (fun i _ => lim i)
  rw [total] at s
  simp [labels,L] at s
  omega

theorem five_changes {w : Plan} (h : robust 5 w) : 62 ≤ w.length := by
  by_contra! small
  have a := long6 (h 0)
  have b := long6 (h 1)
  have c := long6 (h 2)
  have d := lengths w
  have bound (i : L) : 8 ≤ (labels w).count i := by
    have := short_projection (h 0) (by omega) i
    have := short_projection (h 1) (by omega) i
    have := short_projection (h 2) (by omega) i
    have := counts w i
    omega
  have := lower_by_label w 8 bound
  omega

def price : ℕ → ℕ
  | 0 => 16 | 1 => 23 | 2 => 34 | 3 => 44 | 4 => 54 | 5 => 62 | _ => 0

theorem theorem20_lower (z : ℕ) (hz : z ≤ 5) (w : Plan) (h : robust z w) :
    price z ≤ w.length := by
  interval_cases z
  · exact stationary h
  · have := basic (by decide : 1 ≤ 4) h; simp [price]; omega
  · exact two_changes h
  · have := basic (by decide : 3 ≤ 4) h; simp [price]; omega
  · have := basic (by decide : 4 ≤ 4) h; simp [price]; omega
  · exact five_changes h

end VolumeII.Cuts
