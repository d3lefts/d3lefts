import GEBlockProductSupport

/-! The converse to the block-product connectivity theorem. An actual
nontrivial local edge supports a normalized block-product law with two
positive atoms. Other blocks are deterministic singletons. -/
namespace Nightfall.GEv6.BlockProductSupport
open Finset Nightfall.GEv6.SupportCommon

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

def edgeBlock (S : Finset ι) (i : ι) : Option ι :=
  if i ∈ S then none else some i

theorem edgeBlock_size (S : Finset ι) (k : ℕ) (hS : S.card ≤ k)
    (hk : 1 ≤ k) (b : Option ι) :
    (univ.filter (fun i => edgeBlock S i = b)).card ≤ k := by
  cases b with
  | none =>
    have he : (univ.filter (fun i => edgeBlock S i = none)) = S := by
      ext i
      by_cases hi : i ∈ S <;> simp [edgeBlock,hi]
    rw [he]
    exact hS
  | some j =>
    calc
      _ ≤ ({j} : Finset ι).card := by
        apply Finset.card_le_card
        intro i hi
        have he := (Finset.mem_filter.mp hi).2
        by_cases hs : i ∈ S
        · simp [edgeBlock,hs] at he
        · simpa [edgeBlock,hs] using he
      _ ≤ k := by simpa using hk

open Classical in
noncomputable def edgeFactor (S : Finset ι) (x y : ∀ i, A i)
    (b : Option ι) (z : ∀ i, A i) : ℝ :=
  match b with
  | none => if (∀ i ∈ S, z i = x i) ∨ (∀ i ∈ S, z i = y i) then 1/2 else 0
  | some i => if i ∈ S then 1 else if z i = x i then 1 else 0

theorem edgeFactor_nonneg (S : Finset ι) (x y : ∀ i, A i) (b : Option ι)
    (z : ∀ i, A i) : 0 ≤ edgeFactor S x y b z := by
  classical
  cases b with
  | none =>
    simp only [edgeFactor]
    split <;> norm_num
  | some i =>
    simp only [edgeFactor]
    split
    · norm_num
    · split <;> norm_num

theorem edgeFactor_local (S : Finset ι) (x y : ∀ i, A i)
    (b : Option ι) (z z' : ∀ i, A i)
    (h : ∀ i, edgeBlock S i = b → z i = z' i) :
    edgeFactor S x y b z = edgeFactor S x y b z' := by
  classical
  cases b with
  | none =>
    have he (i : ι) (hi : i ∈ S) : z i = z' i :=
      h i (by simp [edgeBlock,hi])
    have h₁ : (∀ i ∈ S, z i = x i) ↔ (∀ i ∈ S, z' i = x i) :=
      ⟨fun h₀ i hi => (he i hi).symm.trans (h₀ i hi),
       fun h₀ i hi => (he i hi).trans (h₀ i hi)⟩
    have h₂ : (∀ i ∈ S, z i = y i) ↔ (∀ i ∈ S, z' i = y i) :=
      ⟨fun h₀ i hi => (he i hi).symm.trans (h₀ i hi),
       fun h₀ i hi => (he i hi).trans (h₀ i hi)⟩
    simp only [edgeFactor,h₁,h₂]
  | some j =>
    by_cases hj : j ∈ S
    · simp [edgeFactor,hj]
    · have he := h j (by simp [edgeBlock,hj])
      simp [edgeFactor,hj,he]

/-- Each factor equals one off the exceptional block for an endpoint,
and the exceptional factor equals one half. For any other point a factor
is zero. Hence the product is the uniform two-point law. -/
theorem edgeFactor_product (S : Finset ι) (x y z : ∀ i, A i)
    (hxy : ∀ i ∉ S, x i = y i) :
    (∏ b : Option ι, edgeFactor S x y b z) =
      if z = x ∨ z = y then (1/2 : ℝ) else 0 := by
  classical
  by_cases hz : z = x ∨ z = y
  · rw [if_pos hz]
    have hout (i : ι) (hi : i ∉ S) : z i = x i := by
      rcases hz with rfl | rfl
      · rfl
      · exact (hxy i hi).symm
    have hn : edgeFactor S x y none z = 1/2 := by
      have hh : (∀ i ∈ S, z i = x i) ∨ (∀ i ∈ S, z i = y i) := by
        rcases hz with rfl | rfl
        · exact Or.inl (fun _ _ => rfl)
        · exact Or.inr (fun _ _ => rfl)
      simp [edgeFactor,hh]
    rw [Finset.prod_eq_single none]
    · exact hn
    · intro b _ hb
      cases b with
      | none => exact (hb rfl).elim
      | some i =>
        by_cases hi : i ∈ S
        · simp [edgeFactor,hi]
        · simp [edgeFactor,hi,hout i hi]
    · simp
  · rw [if_neg hz]
    by_cases hout : ∀ i ∉ S, z i = x i
    · have hn : ¬ ((∀ i ∈ S, z i = x i) ∨ (∀ i ∈ S, z i = y i)) := by
        intro h
        apply hz
        rcases h with hx | hy
        · left
          funext i
          by_cases hi : i ∈ S
          · exact hx i hi
          · exact hout i hi
        · right
          funext i
          by_cases hi : i ∈ S
          · exact hy i hi
          · exact (hout i hi).trans (hxy i hi)
      exact Finset.prod_eq_zero (mem_univ none) (by simp [edgeFactor,hn])
    · push_neg at hout
      obtain ⟨i,hi,hne⟩ := hout
      exact Finset.prod_eq_zero (mem_univ (some i)) (by simp [edgeFactor,hi,hne])

theorem edgeFactor_total (S : Finset ι) (x y : ∀ i, A i)
    (hne : x ≠ y) (hxy : ∀ i ∉ S, x i = y i) :
    ∑ z : (∀ i, A i), ∏ b : Option ι, edgeFactor S x y b z = 1 := by
  classical
  simp_rw [edgeFactor_product S x y _ hxy]
  have he (z : ∀ i, A i) :
      (if z = x ∨ z = y then (1/2 : ℝ) else 0) =
        (if z = x then (1/2 : ℝ) else 0) + (if z = y then (1/2 : ℝ) else 0) := by
    by_cases hx : z = x
    · subst z
      norm_num [hne]
    · by_cases hy : z = y <;> simp [hx,hy,Ne.symm hne]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  norm_num

/-- Every nontrivial local edge is realized by an allowed normalized law
on a partition with blocks of size at most k. -/
theorem edge_product_witness (Ω : Set (∀ i, A i)) (k : ℕ) (hk : 1 ≤ k)
    {x y : ∀ i, A i} (h : Edge Ω k x y) (hne : x ≠ y) :
    ∃ (blk : ι → Option ι) (q : Option ι → (∀ i, A i) → ℝ),
      (∀ b, (univ.filter (fun i => blk i = b)).card ≤ k) ∧
      (∀ b z, 0 ≤ q b z) ∧
      (∀ b z z', (∀ i, blk i = b → z i = z' i) → q b z = q b z') ∧
      (∑ z : (∀ i, A i), ∏ b, q b z) = 1 ∧
      (∀ z, 0 < ∏ b, q b z → z ∈ Ω) ∧
      0 < (∏ b, q b x) ∧ 0 < (∏ b, q b y) := by
  classical
  let S := univ.filter (fun i => x i ≠ y i)
  obtain ⟨hS,hagree⟩ := agree_of_edge h
  refine ⟨edgeBlock S,edgeFactor S x y,edgeBlock_size S k hS hk,
    edgeFactor_nonneg S x y,edgeFactor_local S x y,edgeFactor_total S x y hne hagree,
    ?_,?_,?_⟩
  · intro z hz
    rw [edgeFactor_product S x y z hagree] at hz
    by_cases he : z = x ∨ z = y
    · rcases he with rfl | rfl
      · exact h.1
      · exact h.2.1
    · simp [he] at hz
  · rw [edgeFactor_product S x y x hagree,if_pos (Or.inl rfl)]
    norm_num
  · rw [edgeFactor_product S x y y hagree,if_pos (Or.inr rfl)]
    norm_num

end Nightfall.GEv6.BlockProductSupport
