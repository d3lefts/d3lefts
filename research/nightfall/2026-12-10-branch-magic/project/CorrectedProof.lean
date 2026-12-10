import CorrectedStatements

namespace BranchMagic

private theorem common_history {X : Type} (read : List ℝ → X → ℝ)
    (δ : ℝ) (x y : X)
    (hclose : ∀ h : List ℝ, |read h x - read h y| ≤ 2 * δ)
    (n : ℕ) :
    ∃ h : List ℝ, LegalHistory read δ x n h ∧ LegalHistory read δ y n h := by
  induction n with
  | zero => exact ⟨[], .nil, .nil⟩
  | succ n ih =>
    obtain ⟨h, hx, hy⟩ := ih
    let a : ℝ := (read h x + read h y) / 2
    have hab := abs_le.mp (hclose h)
    have hax : |a - read h x| ≤ δ := by
      apply abs_le.mpr
      constructor <;> dsimp [a] <;> linarith [hab.1, hab.2]
    have hay : |a - read h y| ≤ δ := by
      apply abs_le.mpr
      constructor <;> dsimp [a] <;> linarith [hab.1, hab.2]
    exact ⟨a :: h, .step a hx hax, .step a hy hay⟩

theorem prop66_corrected : prop66Corrected := by
  intro X inst K s L M δ n read decode hL hM hδ hmem hdist hread
  let r : ℝ := min (δ / M) (L / 2)
  let d : ℝ := 2 * r
  have hr0 : 0 ≤ r := le_min (div_nonneg hδ hM.le) (by linarith)
  have hrL : r ≤ L / 2 := min_le_right _ _
  have hrδ : r ≤ δ / M := min_le_left _ _
  have hmul : r * M ≤ δ := (le_div_iff₀ hM).mp hrδ
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hdL : d ≤ L := by dsimp [d]; linarith
  have hxK : s 0 ∈ K := hmem 0 (le_refl _) hL.le
  have hyK : s d ∈ K := hmem d hd0 hdL
  have hsep : dist (s 0) (s d) = 2 * r := hdist d hd0 hdL
  have hclose : ∀ h : List ℝ, |read h (s 0) - read h (s d)| ≤ 2 * δ := by
    intro h
    calc
      |read h (s 0) - read h (s d)| ≤ M * dist (s 0) (s d) :=
        hread h (s 0) hxK (s d) hyK
      _ = M * (2 * r) := by rw [hsep]
      _ ≤ 2 * δ := by nlinarith only [hmul]
  obtain ⟨h, hx, hy⟩ := common_history read δ (s 0) (s d) hclose n
  by_cases hfar : r ≤ dist (s 0) (decode h)
  · exact ⟨s 0, hxK, h, hx, hfar⟩
  · have ht := dist_triangle (s 0) (decode h) (s d)
    rw [hsep, dist_comm (decode h) (s d)] at ht
    have hyfar : r ≤ dist (s d) (decode h) := by
      have hnear := lt_of_not_ge hfar
      linarith
    exact ⟨s d, hyK, h, hy, hyfar⟩

end BranchMagic
