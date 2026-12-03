import GELocalMoveDim

/-! Generation and Extraction v6, Section 8: character-state `k`-marginals.

For a binary linear code `C` and a linear functional `ℓ`, the character state is
`ψ_ℓ = |C|^{-1/2} Σ_{c ∈ C} (-1)^{ℓ(c)} |c⟩`.  Its expectation of an operator `M` is
`|C|^{-1} Σ_{u,v ∈ C} (-1)^{ℓ(u)+ℓ(v)} M_{uv}`; we work with the unnormalized sum
`expect`, which differs by the common positive factor `|C|^{-1}`.

**Theorem** (`expect_local_eq_iff`).  Two character states give the same expectation for
every operator supported on at most `k` sites (equivalently, have the same `k`-site
reduced states) iff the two characters agree on `V_k`, the span of codewords of weight
at most `k`.  The equivalence between equal local expectations and equal reduced states
is the standard duality and is not formalized here. -/

namespace Nightfall.GEv6.CharacterMarginals

open Finset Nightfall.GEv6.LocalMove

variable {n : ℕ}

/-- `(-1)^a` for `a ∈ F₂`. -/
def sgn (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

theorem one_ne_zero_z2 : (1 : ZMod 2) ≠ 0 := by decide

theorem one_add_one_z2 : (1 : ZMod 2) + 1 = 0 := by decide

theorem sub_eq_add_z2 : ∀ a b : ZMod 2, a - b = a + b := by decide

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn, one_ne_zero_z2, one_add_one_z2]

theorem sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn, one_ne_zero_z2]

theorem sgn_inj {a b : ZMod 2} (h : sgn a = sgn b) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · exfalso
    simp [sgn, one_ne_zero_z2] at h <;> norm_num at h
  · exfalso
    simp [sgn, one_ne_zero_z2] at h <;> norm_num at h
  · rfl

/-- An operator supported on `S`: matrix `L` on the `S`-coordinates, identity elsewhere. -/
def localOpW (S : Finset (Fin n)) (L : Matrix (S → ZMod 2) (S → ZMod 2) ℂ) :
    Matrix (Word n) (Word n) ℂ :=
  fun u v => if (∀ i, i ∉ S → u i = v i) then L (fun i => u i) (fun i => v i) else 0

/-- Unnormalized expectation `|C| ⟨ψ_ℓ| M |ψ_ℓ⟩` of the (real) character state. -/
noncomputable def expect (C : Submodule (ZMod 2) (Word n)) (ℓ : Word n →ₗ[ZMod 2] ZMod 2)
    (M : Matrix (Word n) (Word n) ℂ) : ℂ :=
  ∑ u ∈ codeSet C, ∑ v ∈ codeSet C, sgn (ℓ u) * sgn (ℓ v) * M u v

theorem sgn_pair (ℓ : Word n →ₗ[ZMod 2] ZMod 2) (u v : Word n) :
    sgn (ℓ u) * sgn (ℓ v) = sgn (ℓ (u - v)) := by
  rw [map_sub, ← sgn_add, sub_eq_add_z2]

theorem wt_sub_le {S : Finset (Fin n)} {u v : Word n} (h : ∀ i, i ∉ S → u i = v i) :
    wt (u - v) ≤ S.card := by
  unfold wt
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi
  by_contra hiS
  apply hi.2
  rw [Pi.sub_apply, h i hiS, sub_self]

variable {C : Submodule (ZMod 2) (Word n)} {k : ℕ}

open Classical in
theorem mem_codeSet {u : Word n} : u ∈ codeSet C ↔ u ∈ C := by
  unfold codeSet
  simp

/-- Characters agreeing on `V_k` have equal `k`-local expectations. -/
theorem expect_eq_of_agree {ℓ ℓ' : Word n →ₗ[ZMod 2] ZMod 2}
    (h : ∀ g ∈ lowSpan C k, ℓ g = ℓ' g) {S : Finset (Fin n)} (hS : S.card ≤ k)
    (L : Matrix (S → ZMod 2) (S → ZMod 2) ℂ) :
    expect C ℓ (localOpW S L) = expect C ℓ' (localOpW S L) := by
  unfold expect
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hc : ∀ i, i ∉ S → u i = v i
  · have huC : u ∈ C := mem_codeSet.mp hu
    have hvC : v ∈ C := mem_codeSet.mp hv
    have hlow : u - v ∈ lowSpan C k := by
      apply Submodule.subset_span
      exact And.intro (C.sub_mem huC hvC) (le_trans (wt_sub_le hc) hS)
    rw [sgn_pair, sgn_pair, h _ hlow]
  · simp only [localOpW, if_neg hc, mul_zero]

/-- The shift `X^g` on the `S`-coordinates. -/
def shiftMat (S : Finset (Fin n)) (g : Word n) : Matrix (S → ZMod 2) (S → ZMod 2) ℂ :=
  fun r s => if r = (fun i : S => s i + g i) then 1 else 0

theorem localOpW_shift {S : Finset (Fin n)} {g : Word n} (hg : ∀ i, i ∉ S → g i = 0)
    (u v : Word n) : localOpW S (shiftMat S g) u v = if u = v + g then 1 else 0 := by
  simp only [localOpW, shiftMat]
  by_cases huv : u = v + g
  · have hc : ∀ i, i ∉ S → u i = v i := fun i hi => by
      rw [huv, Pi.add_apply, hg i hi, add_zero]
    have hr : (fun i : S => u i) = (fun i : S => v i + g i) := by
      funext i
      rw [huv, Pi.add_apply]
    rw [if_pos hc, if_pos hr, if_pos huv]
  · have hne : ¬ ((∀ i, i ∉ S → u i = v i) ∧
        (fun i : S => u i) = (fun i : S => v i + g i)) := by
      rintro ⟨hc, hr⟩
      apply huv
      funext i
      by_cases hi : i ∈ S
      · exact congrFun hr ⟨i, hi⟩
      · rw [hc i hi, Pi.add_apply, hg i hi, add_zero]
    rw [if_neg huv]
    split_ifs with h1 h2
    · exact (hne ⟨h1, h2⟩).elim
    · rfl
    · rfl

/-- The shift by a codeword `g` has expectation `|C| (-1)^{ℓ(g)}` in `ψ_ℓ`. -/
theorem shift_expect {S : Finset (Fin n)} {g : Word n} (hgC : g ∈ C)
    (hg : ∀ i, i ∉ S → g i = 0) (ℓ : Word n →ₗ[ZMod 2] ZMod 2) :
    expect C ℓ (localOpW S (shiftMat S g)) = ((codeSet C).card : ℂ) * sgn (ℓ g) := by
  unfold expect
  simp_rw [localOpW_shift hg]
  rw [Finset.sum_comm]
  have hinner : ∀ v ∈ codeSet C,
      (∑ u ∈ codeSet C, sgn (ℓ u) * sgn (ℓ v) * (if u = v + g then (1 : ℂ) else 0)) =
        sgn (ℓ g) := by
    intro v hv
    have hvg : v + g ∈ codeSet C := mem_codeSet.mpr (C.add_mem (mem_codeSet.mp hv) hgC)
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' (codeSet C) (v + g), if_pos hvg, map_add, sgn_add]
    calc sgn (ℓ v) * sgn (ℓ g) * sgn (ℓ v) = (sgn (ℓ v) * sgn (ℓ v)) * sgn (ℓ g) := by ring
      _ = sgn (ℓ g) := by rw [sgn_mul_self, one_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]

/-- Equal `k`-local expectations force agreement on `V_k`. -/
theorem agree_of_expect_eq {ℓ ℓ' : Word n →ₗ[ZMod 2] ZMod 2}
    (h : ∀ S : Finset (Fin n), S.card ≤ k → ∀ L : Matrix (S → ZMod 2) (S → ZMod 2) ℂ,
      expect C ℓ (localOpW S L) = expect C ℓ' (localOpW S L)) :
    ∀ g ∈ lowSpan C k, ℓ g = ℓ' g := by
  have hgen : ∀ g ∈ lowWords C k, ℓ g = ℓ' g := by
    intro g hg
    by_contra hne
    have hgC : g ∈ C := hg.1
    have hS : (univ.filter (fun i => g i ≠ 0)).card ≤ k := hg.2
    have hsupp : ∀ i, i ∉ univ.filter (fun i => g i ≠ 0) → g i = 0 := by
      intro i hi
      by_contra hgi
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩)
    have heq := h _ hS (shiftMat _ g)
    rw [shift_expect hgC hsupp, shift_expect hgC hsupp] at heq
    have hcard : ((codeSet C).card : ℂ) ≠ 0 := by
      have : 0 < (codeSet C).card := Finset.card_pos.mpr ⟨0, mem_codeSet.mpr C.zero_mem⟩
      exact_mod_cast this.ne'
    exact hne (sgn_inj (mul_left_cancel₀ hcard heq))
  intro g hg
  have hle : lowSpan C k ≤ LinearMap.ker (ℓ - ℓ') := by
    apply Submodule.span_le.mpr
    intro g' hg'
    show g' ∈ LinearMap.ker (ℓ - ℓ')
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact hgen g' hg'
  have hk := hle hg
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hk
  exact hk

/-- **Character-state `k`-marginal indistinguishability.** Two character states of `C`
have identical expectations for all operators supported on at most `k` sites iff their
characters agree on `V_k`. -/
theorem expect_local_eq_iff (ℓ ℓ' : Word n →ₗ[ZMod 2] ZMod 2) :
    (∀ S : Finset (Fin n), S.card ≤ k → ∀ L : Matrix (S → ZMod 2) (S → ZMod 2) ℂ,
      expect C ℓ (localOpW S L) = expect C ℓ' (localOpW S L)) ↔
      ∀ g ∈ lowSpan C k, ℓ g = ℓ' g :=
  ⟨agree_of_expect_eq, fun h _ hS L => expect_eq_of_agree h hS L⟩

end Nightfall.GEv6.CharacterMarginals
