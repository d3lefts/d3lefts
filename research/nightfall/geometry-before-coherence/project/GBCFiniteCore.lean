import Mathlib

/-! GBC v4.1 initial source candidates. The matrix entries and partial trace
below are actual finite sums, not an abstract marginal oracle. -/
namespace Nightfall.GBC

abbrev Word (ι : Type*) := ι → ZMod 2

noncomputable instance instFintypeZModTwo : Fintype (ZMod 2) := Fintype.ofFinite (ZMod 2)
noncomputable instance instFintypeWord {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Fintype (Word ι) := Fintype.ofFinite (Word ι)
abbrev Op (ι : Type*) := Matrix (Word ι) (Word ι) ℂ

section Marginal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def diffSites (x y : Word ι) : Finset ι :=
  Finset.univ.filter (fun i => x i ≠ y i)

def outsideEq (A : Finset ι) (x y : Word ι) : Prop :=
  ∀ i, i ∉ A → x i = y i

def restrictWord (A : Finset ι) (x : Word ι) : Word A :=
  fun i => x i

noncomputable def marginal (A : Finset ι) (M : Op ι) : Op A := by
  classical
  exact fun u v => ∑ x : Word ι, ∑ y : Word ι,
    if restrictWord A x = u ∧ restrictWord A y = v ∧ outsideEq A x y
    then M x y else 0

def codeSupported (C : Set (Word ι)) (M : Op ι) : Prop :=
  ∀ x y, x ∉ C ∨ y ∉ C → M x y = 0

theorem outsideEq_diffSites_subset (A : Finset ι) (x y : Word ι)
    (h : outsideEq A x y) : diffSites x y ⊆ A := by
  intro i hi
  by_contra hn
  have hne : x i ≠ y i := (Finset.mem_filter.mp hi).2
  exact hne (h i hn)

/-- Marginals below the minimum code distance depend only on diagonal entries. -/
theorem marginal_eq_below_distance (C : Set (Word ι)) (M N : Op ι)
    (hM : codeSupported C M) (hN : codeSupported C N)
    (hdiag : ∀ x, M x x = N x x) (d : ℕ)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (diffSites x y).card)
    (A : Finset ι) (hA : A.card < d) : marginal A M = marginal A N := by
  classical
  ext u v
  unfold marginal
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases h : restrictWord A x = u ∧ restrictWord A y = v ∧ outsideEq A x y
  · simp only [if_pos h]
    by_cases hxC : x ∈ C
    · by_cases hyC : y ∈ C
      · by_cases hxy : x = y
        · subst y
          exact hdiag x
        · have hle := Finset.card_le_card (outsideEq_diffSites_subset A x y h.2.2)
          exact (False.elim (Nat.not_lt_of_ge ((hdist x hxC y hyC hxy).trans hle) hA))
      · rw [hM x y (Or.inr hyC), hN x y (Or.inr hyC)]
    · rw [hM x y (Or.inl hxC), hN x y (Or.inl hxC)]
  · simp [h]

/-- Injective restriction isolates a matrix entry in the actual partial trace. -/
theorem marginal_entry_of_injective_restriction (C : Set (Word ι))
    (M : Op ι) (hM : codeSupported C M) (A : Finset ι)
    (hinj : Set.InjOn (restrictWord A) C) (x y : Word ι)
    (hx : x ∈ C) (hy : y ∈ C) (hout : outsideEq A x y) :
    marginal A M (restrictWord A x) (restrictWord A y) = M x y := by
  classical
  unfold marginal
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp [hout]
    · intro b hb hby
      by_cases hbC : b ∈ C
      · have hne : restrictWord A b ≠ restrictWord A y := fun he => hby (hinj hbC hy he)
        simp [hne]
      · simp [hM x b (Or.inr hbC)]
    · simp
  · intro a ha hax
    apply Finset.sum_eq_zero
    intro b hb
    by_cases haC : a ∈ C
    · have hne : restrictWord A a ≠ restrictWord A x := fun he => hax (hinj haC hx he)
      simp [hne]
    · simp [hM a b (Or.inl haC)]
  · simp

end Marginal

section Dephase
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def dephase (damp : ℂ) (M : Op ι) : Op ι :=
  fun x y => damp ^ (diffSites x y).card * M x y

theorem diffSites_self (x : Word ι) : diffSites x x = ∅ := by
  ext i
  simp [diffSites]

theorem dephase_diagonal (damp : ℂ) (M : Op ι) (x : Word ι) :
    dephase damp M x x = M x x := by
  simp [dephase, diffSites_self]

theorem dephase_one (M : Op ι) : dephase 1 M = M := by
  ext x y
  simp [dephase]

theorem dephase_comp (damp μ : ℂ) (M : Op ι) :
    dephase damp (dephase μ M) = dephase (damp * μ) M := by
  ext x y
  simp [dephase, mul_pow, mul_assoc]

theorem dephase_inverse (damp : ℂ) (hdamp : damp ≠ 0) (M : Op ι) :
    dephase damp⁻¹ (dephase damp M) = M := by
  rw [dephase_comp, inv_mul_cancel₀ hdamp, dephase_one]

theorem dephase_inverse_right (damp : ℂ) (hdamp : damp ≠ 0) (M : Op ι) :
    dephase damp (dephase damp⁻¹ M) = M := by
  rw [dephase_comp, mul_inv_cancel₀ hdamp, dephase_one]

end Dephase
end Nightfall.GBC
