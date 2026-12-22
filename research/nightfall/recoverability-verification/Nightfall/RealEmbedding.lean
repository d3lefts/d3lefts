import Nightfall.Admissibility
namespace Nightfall.Recoverability

/-- For any characteristic-zero field embedded into the reals, signed
    template admissibility is independent of the particular field. -/
theorem embedded_label_rational_iff {K D I : Type*}
    [Field K] [CharZero K] [DecidableEq K] [Fintype D] [Fintype I] [DecidableEq I]
    (e : K →+* ℝ) (α : I → D ⊕ D → ℕ) (T : Finset ℚ)
    (L : PhaseTemplate I T) (hT : ∀ t ∈ T, t = -1 ∨ t = 1) :
    interpretedLabel (Rat.castHom K) α T L ↔ labelAdmissible α T L := by
  classical
  constructor
  · intro h
    have h' := interpretedLabel_map (Rat.castHom K) e α T L h
    have he : e.comp (Rat.castHom K) = Rat.castHom ℝ := Subsingleton.elim _ _
    rw [he] at h'
    exact (real_label_rational_witness α T L hT).mp h'
  · rintro ⟨x,y,hxy,hS,hrow⟩
    have h' : interpretedLabel (RingHom.id ℚ) α T L := by
      exact ⟨x,y,hxy,hS,by simpa using hrow⟩
    simpa using interpretedLabel_map (RingHom.id ℚ) (Rat.castHom K) α T L h'

end Nightfall.Recoverability
