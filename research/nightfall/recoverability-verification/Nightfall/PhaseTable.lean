import Nightfall.Phase

open scoped BigOperators
namespace Nightfall.Recoverability

noncomputable def safety {m : ℕ} (H G : Fin m → ℝ) : ℝ :=
  ∏ j, (G j)^2 / ((H j)^2+(G j)^2)

noncomputable def perturbation {m : ℕ} (H G f : Fin m → ℝ) (j : Fin m) : ℝ :=
  safety H G * (f j / (1+(f j)^2)) / (8*m)

noncomputable def prefixSign {m : ℕ} (p : Fin m → Bool) (j : Fin m) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin m => i ≤ j), if p i then -1 else 1

/-- Concrete phase in equation (phase), at an arbitrary fixed selector.
    False is the +1 hidden sign; true is -1. -/
noncomputable def phaseTable {m : ℕ} (H G f : Fin m → ℝ) (p : Fin m → Bool) : ℂ :=
  (∏ j, if p j then endpointPhase (H j) (G j) else 1) *
    ∏ j, cayley (prefixSign p j * perturbation H G f j)

theorem safety_bounds {m : ℕ} (H G : Fin m → ℝ)
    (hn : ∀ j, 0 < (H j)^2+(G j)^2) :
    0 ≤ safety H G ∧ safety H G ≤ 1 := by
  classical
  unfold safety
  have hn' (j : Fin m) : 0 ≤ (G j)^2/((H j)^2+(G j)^2) :=
    div_nonneg (sq_nonneg _) (hn j).le
  exact ⟨Finset.prod_nonneg (fun j _ => hn' j),
    Finset.prod_le_one₀ (fun j _ => hn' j) (fun j _ => by
      rw [div_le_iff₀ (hn j)]
      nlinarith [sq_nonneg (H j)])⟩

theorem safety_zero_of_perfect {m : ℕ} (H G : Fin m → ℝ) (j : Fin m)
    (hj : G j = 0) : safety H G = 0 := by
  unfold safety
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem perturbation_bound {m : ℕ} (H G f : Fin m → ℝ)
    (hn : ∀ j, 0 < (H j)^2+(G j)^2)
    (hm : 0 < m) (j : Fin m) :
    |perturbation H G f j| ≤ safety H G / (16*m) := by
  have hM : 0 < (m : ℝ) := by exact_mod_cast hm
  have h0 := (safety_bounds H G hn).1
  have hb := bounded_fraction (f j)
  unfold perturbation
  rw [abs_div, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by positivity : (0:ℝ) ≤ 8*m)]
  have hl := mul_le_mul_of_nonneg_left hb h0
  calc
    _ ≤ (safety H G * (1/2))/(8*m) :=
      div_le_div_of_nonneg_right hl (by positivity)
    _ = _ := by field_simp <;> ring

theorem phaseTable_unit {m : ℕ} (H G f : Fin m → ℝ) (p : Fin m → Bool)
    (hn : ∀ j, 0 < (H j)^2+(G j)^2) :
    Complex.normSq (phaseTable H G f p) = 1 := by
  classical
  unfold phaseTable
  rw [Complex.normSq_mul, map_prod, map_prod]
  have h1 : ∀ j : Fin m, Complex.normSq
      (if p j then endpointPhase (H j) (G j) else 1) = 1 := by
    intro j
    cases hp : p j <;> simp [hp, endpointPhase_normSq (hn j).ne']
  simp [h1, cayley_normSq]

theorem phaseTable_unperturbed {m : ℕ} (H G f : Fin m → ℝ) (p : Fin m → Bool)
    (h : safety H G = 0) :
    phaseTable H G f p = ∏ j, if p j then endpointPhase (H j) (G j) else 1 := by
  simp [phaseTable, perturbation, h, (cayley_one 0).mpr rfl]

/-- Complete scalar endpoint model for a single chosen set of factors.
    This does not assert that the physical optimum equals this function. -/
noncomputable def productVisibility {m : ℕ} (H G : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  ∏ j ∈ S, localNorm (H j) (G j)

theorem productVisibility_zero {m : ℕ} (H G : Fin m → ℝ) (S : Finset (Fin m))
    (hn : ∀ j, 0 < (H j)^2+(G j)^2) :
    productVisibility H G S = 0 ↔ ∃ j ∈ S, H j = 0 := by
  unfold productVisibility
  rw [Finset.prod_eq_zero_iff]
  simp [localNorm_zero (hn _)]

theorem productVisibility_one {m : ℕ} (H G : Fin m → ℝ) (S : Finset (Fin m))
    (hn : ∀ j, 0 < (H j)^2+(G j)^2) :
    productVisibility H G S = 1 ↔ ∀ j ∈ S, G j = 0 := by
  classical
  unfold productVisibility
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.forall_mem_insert]
    have ha0 := (localNorm_bounds (hn a)).1
    have ha1 := (localNorm_bounds (hn a)).2
    have hS0 : 0 ≤ ∏ j ∈ S, localNorm (H j) (G j) :=
      Finset.prod_nonneg (fun j _ => (localNorm_bounds (hn j)).1)
    have hS1 : ∏ j ∈ S, localNorm (H j) (G j) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => (localNorm_bounds (hn j)).1)
        (fun j _ => (localNorm_bounds (hn j)).2)
    constructor
    · intro h
      have hla : 1 ≤ localNorm (H a) (G a) := by
        calc
          1 = localNorm (H a) (G a) * ∏ j ∈ S, localNorm (H j) (G j) := h.symm
          _ ≤ localNorm (H a) (G a) * 1 := mul_le_mul_of_nonneg_left hS1 ha0
          _ = _ := mul_one _
      have hla' := le_antisymm ha1 hla
      refine ⟨(localNorm_one (hn a)).mp hla',ih.mp ?_⟩
      simpa [hla'] using h
    · rintro ⟨h1,h2⟩
      rw [(localNorm_one (hn a)).mpr h1, ih.mpr h2, one_mul]

end Nightfall.Recoverability
