import Mathlib

/-! # Shared lemmas -/

namespace Nightfall.Realization

/-- The cone over a compact base is closed. -/
theorem isClosed_cone_of_base {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] [T2Space E] (u : E → ℝ) (hu : Continuous u)
    (hlin : ∀ (a : ℝ) x, u (a • x) = a * u x) (B : Set E) (hB : IsCompact B)
    (h1 : ∀ b ∈ B, u b = 1) : IsClosed {y | ∃ a : ℝ, 0 ≤ a ∧ ∃ b ∈ B, y = a • b} := by
  have hcpt : ∀ R : ℝ, IsClosed ((fun p : ℝ × E => p.1 • p.2) '' (Set.Icc 0 R ×ˢ B)) := fun R =>
    ((isCompact_Icc.prod hB).image continuous_smul).isClosed
  rw [← closure_subset_iff_isClosed]
  intro y hy
  have hopen : IsOpen {z | u z < u y + 1} := isOpen_lt hu continuous_const
  have h2 : y ∈ closure ({y | ∃ a : ℝ, 0 ≤ a ∧ ∃ b ∈ B, y = a • b} ∩ {z | u z < u y + 1}) := by
    rw [mem_closure_iff] at hy ⊢
    intro o ho hyo
    obtain ⟨z, hz, hzC⟩ := hy (o ∩ {z | u z < u y + 1}) (ho.inter hopen) ⟨hyo, by simp⟩
    exact ⟨z, hz.1, hzC, hz.2⟩
  have h3 : ({y | ∃ a : ℝ, 0 ≤ a ∧ ∃ b ∈ B, y = a • b} ∩ {z | u z < u y + 1}) ⊆
      (fun p : ℝ × E => p.1 • p.2) '' (Set.Icc 0 (u y + 1) ×ˢ B) := by
    rintro _ ⟨⟨a, ha, b, hb, rfl⟩, hz⟩
    refine ⟨(a, b), ⟨⟨ha, ?_⟩, hb⟩, rfl⟩
    have : u (a • b) < u y + 1 := hz
    rw [hlin, h1 b hb, mul_one] at this
    exact this.le
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := closure_minimal h3 (hcpt _) h2
  exact ⟨a, ha.1, b, hb, rfl⟩

end Nightfall.Realization
