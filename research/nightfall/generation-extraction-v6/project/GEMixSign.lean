import GEOneQueryCorollaries

/-! Section 5.1 model and Lemma 5.3 (`lem:sign`, sign decoding). Coordinates `a : ι` carry
labels `ℓ a ∈ V` (not necessarily injective); a piece has translation signs `σ`, and under it
`x_a = σ_a χ_{ℓ(a)}(s)`. After reading `S`, let `Λ = span ℓ(S)`. For `a` in the class of a
representative `r` (that is, `ℓ a + ℓ r ∈ Λ`) there is `S'(a) ⊆ S`, depending only on `ℓ`, `S`,
`a`, `r`, with `∑_{j ∈ S'(a)} ℓ j = ℓ a + ℓ r`; and for every piece and every secret
`ε_a := x_a x_r ∏_{S'(a)} x_j = σ_a σ_r ∏_{S'(a)} σ_j`, a function of the piece alone. -/

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.StructuralInformation.T2UniformParseval

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical

/-- Coordinate value `x_a = σ_a χ_{ℓ(a)}(s)` under a piece with translation signs `σ`. -/
noncomputable def coord (ℓ : ι → V) (σ : ι → ℝ) (s : AddChar V ℂ) (a : ι) : ℝ :=
  σ a * sign s (ℓ a)

theorem sign_zero (s : AddChar V ℂ) : sign s (0 : V) = 1 := by
  simp [sign]

theorem prod_sign (s : AddChar V ℂ) (ℓ : ι → V) (T : Finset ι) :
    ∏ j ∈ T, sign s (ℓ j) = sign s (∑ j ∈ T, ℓ j) := by
  induction T using Finset.induction_on with
  | empty => simp [sign]
  | @insert j T hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih,
      Nightfall.StructuralInformation.T2UniformParseval.sign_mul
        (fun y => binary_add_self_zero y)]

theorem sign_self_mul (s : AddChar V ℂ) (u : V) : sign s u * sign s u = 1 := by
  rw [Nightfall.StructuralInformation.T2UniformParseval.sign_mul
      (fun y => binary_add_self_zero y), binary_add_self_zero, sign_zero]

/-- **Lemma 5.3 (sign decoding), identity.** If `∑_{j ∈ T} ℓ j = ℓ a + ℓ r`, then for every
piece `σ` and every secret `s`, `x_a x_r ∏_{j ∈ T} x_j = σ_a σ_r ∏_{j ∈ T} σ_j`. -/
theorem sign_decoding (ℓ : ι → V) (σ : ι → ℝ) (s : AddChar V ℂ) (a r : ι) (T : Finset ι)
    (hT : ∑ j ∈ T, ℓ j = ℓ a + ℓ r) :
    coord ℓ σ s a * coord ℓ σ s r * ∏ j ∈ T, coord ℓ σ s j =
      σ a * σ r * ∏ j ∈ T, σ j := by
  unfold coord
  rw [Finset.prod_mul_distrib, prod_sign, hT]
  have h1 : sign s (ℓ a) * sign s (ℓ r) * sign s (ℓ a + ℓ r) = 1 := by
    rw [Nightfall.StructuralInformation.T2UniformParseval.sign_mul
      (fun y => binary_add_self_zero y), sign_self_mul]
  calc σ a * sign s (ℓ a) * (σ r * sign s (ℓ r)) * ((∏ j ∈ T, σ j) * sign s (ℓ a + ℓ r)) =
        σ a * σ r * (∏ j ∈ T, σ j) * (sign s (ℓ a) * sign s (ℓ r) * sign s (ℓ a + ℓ r)) := by
          ring
    _ = σ a * σ r * ∏ j ∈ T, σ j := by rw [h1, mul_one]

/-- Sums of subsets of `S`, a subspace (over `F₂` the symmetric difference adds). -/
def subsetSums (ℓ : ι → V) (S : Finset ι) : Submodule (ZMod 2) V where
  carrier := {v | ∃ T ⊆ S, ∑ j ∈ T, ℓ j = v}
  zero_mem' := ⟨∅, Finset.empty_subset _, by simp⟩
  add_mem' := by
    rintro x y ⟨T, hT, rfl⟩ ⟨U, hU, rfl⟩
    refine ⟨(T ∪ U) \ (T ∩ U),
      (Finset.sdiff_subset).trans (Finset.union_subset hT hU), ?_⟩
    have h1 := Finset.sum_sdiff (f := ℓ) (Finset.inter_subset_union : T ∩ U ⊆ T ∪ U)
    have h2 := Finset.sum_union_inter (f := ℓ) (s₁ := T) (s₂ := U)
    have h3 : (∑ j ∈ T ∩ U, ℓ j) + ∑ j ∈ T ∩ U, ℓ j = 0 := binary_add_self_zero _
    calc ∑ j ∈ (T ∪ U) \ (T ∩ U), ℓ j =
          (∑ j ∈ (T ∪ U) \ (T ∩ U), ℓ j) + ((∑ j ∈ T ∩ U, ℓ j) + ∑ j ∈ T ∩ U, ℓ j) := by
            rw [h3, add_zero]
      _ = ((∑ j ∈ (T ∪ U) \ (T ∩ U), ℓ j) + ∑ j ∈ T ∩ U, ℓ j) + ∑ j ∈ T ∩ U, ℓ j := by
            rw [add_assoc]
      _ = (∑ j ∈ T ∪ U, ℓ j) + ∑ j ∈ T ∩ U, ℓ j := by rw [h1]
      _ = (∑ j ∈ T, ℓ j) + ∑ j ∈ U, ℓ j := h2
  smul_mem' := by
    rintro c v ⟨T, hT, rfl⟩
    have hc : c = 0 ∨ c = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) c
    rcases hc with rfl | rfl
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact ⟨T, hT, by simp⟩

/-- Every element of `span ℓ(S)` is the sum of the labels of a subset of `S`. -/
theorem span_subset_sum (ℓ : ι → V) (S : Finset ι) {v : V}
    (hv : v ∈ Submodule.span (ZMod 2) (ℓ '' (S : Set ι))) :
    ∃ T ⊆ S, ∑ j ∈ T, ℓ j = v := by
  have hle : Submodule.span (ZMod 2) (ℓ '' (S : Set ι)) ≤ subsetSums ℓ S := by
    rw [Submodule.span_le]
    rintro u ⟨j, hj, rfl⟩
    refine ⟨{j}, ?_, by simp⟩
    rw [Finset.singleton_subset_iff]
    exact Finset.mem_coe.mp hj
  exact hle hv

/-- **Lemma 5.3 (sign decoding).** Let `Λ = span ℓ(S)` and let `a`, `r` lie in the same class
modulo `Λ` (`ℓ a + ℓ r ∈ Λ`). There is `S'(a) ⊆ S`, chosen from `ℓ`, `S`, `a`, `r` only, such
that for every piece `σ` and every secret `s`,
`x_a x_r ∏_{j ∈ S'(a)} x_j = σ_a σ_r ∏_{j ∈ S'(a)} σ_j`. The left side uses only `a`, `r` and
coordinates of `S`, and the right side depends only on the piece. -/
theorem lem_sign (ℓ : ι → V) (S : Finset ι) (a r : ι)
    (hclass : ℓ a + ℓ r ∈ Submodule.span (ZMod 2) (ℓ '' (S : Set ι))) :
    ∃ T ⊆ S, ∑ j ∈ T, ℓ j = ℓ a + ℓ r ∧
      ∀ (σ : ι → ℝ) (s : AddChar V ℂ),
        coord ℓ σ s a * coord ℓ σ s r * ∏ j ∈ T, coord ℓ σ s j =
          σ a * σ r * ∏ j ∈ T, σ j := by
  obtain ⟨T, hTS, hT⟩ := span_subset_sum ℓ S hclass
  exact ⟨T, hTS, hT, fun σ s => sign_decoding ℓ σ s a r T hT⟩

/-- For the no-query class (`r = a`, `S'(a) = ∅`) the decoded sign is `σ_a²`, i.e. `1` when
`σ_a = ±1`; in particular `ε_0 = 1` when `σ_0 = 1`. -/
theorem decoded_self (ℓ : ι → V) (σ : ι → ℝ) (s : AddChar V ℂ) (a : ι) :
    coord ℓ σ s a * coord ℓ σ s a = σ a * σ a := by
  unfold coord
  calc σ a * sign s (ℓ a) * (σ a * sign s (ℓ a)) = σ a * σ a * (sign s (ℓ a) * sign s (ℓ a)) :=
        by ring
    _ = σ a * σ a := by rw [sign_self_mul, mul_one]

end Nightfall.GEv6.Mix
