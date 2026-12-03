import GEParallelCost
import GEWeylRank

/-! Generation and Extraction v6, Section 8 (§D of the unification note): intersecting codes.

A binary linear code `C` is *intersecting* if any two nonzero codewords share a nonzero
coordinate.  For intersecting `C`:

* `blockCode_unique`, `pow_sum_finrank_blockCode_le`: in any partition into blocks of size
  at most `k`, at most one block subcode `C(b)` is nonzero, so
  `2^{Σ_b dim C(b)} ≤ |W_k|` with `W_k = {g ∈ C : wt g ≤ k}`; hence `2^{P_k} ≤ |W_k|`.
* `exists_coeffs_of_support`: the support of every nonzero codeword is an information set:
  every `λ ∈ C*` is a combination of the coordinate evaluations on that support.
* `admissible_iff_wt`, `finrank_compressedPaulis_intersecting`: if some nonzero codeword
  has weight at most `k` (i.e. `k ≥ d`), the admissible pairs are exactly `W_k × C*`, so the
  direct observable rank is `R_k = |W_k| · |C*|`.
Finite exact statements. -/

namespace Nightfall.GEv6.Intersecting

open Finset Classical Nightfall.GEv6.LocalMove Nightfall.GEv6.Parallel Nightfall.GEv6.WeylRank

noncomputable section

variable {n : ℕ}

/-- Any two nonzero codewords share a nonzero coordinate. -/
def IsIntersecting (C : Submodule (ZMod 2) (Word n)) : Prop :=
  ∀ g ∈ C, ∀ h ∈ C, g ≠ 0 → h ≠ 0 → ∃ i, g i ≠ 0 ∧ h i ≠ 0

variable {C : Submodule (ZMod 2) (Word n)} {β : Type*} [Fintype β] [DecidableEq β]
  {blk : Fin n → β}

theorem supp_of_blockCode {b : β} {v : Word n} (hv : v ∈ blockCode C blk b) {i : Fin n}
    (hi : v i ≠ 0) : blk i = b := by
  by_contra hb
  have h := congrFun (mem_blockCode.mp hv).2 i
  rw [mask_apply, if_neg hb] at h
  exact hi h.symm

/-- **At most one block contributes** for an intersecting code. -/
theorem blockCode_unique (hC : IsIntersecting C) {b₁ b₂ : β} (h₁ : blockCode C blk b₁ ≠ ⊥)
    (h₂ : blockCode C blk b₂ ≠ ⊥) : b₁ = b₂ := by
  obtain ⟨g₁, hg₁, hg₁0⟩ := Submodule.ne_bot_iff _ |>.mp h₁
  obtain ⟨g₂, hg₂, hg₂0⟩ := Submodule.ne_bot_iff _ |>.mp h₂
  obtain ⟨i, hi₁, hi₂⟩ := hC g₁ (mem_blockCode.mp hg₁).1 g₂ (mem_blockCode.mp hg₂).1 hg₁0 hg₂0
  exact (supp_of_blockCode hg₁ hi₁).symm.trans (supp_of_blockCode hg₂ hi₂)

theorem blockCode_sub_low {k : ℕ} (hblk : ∀ b, (univ.filter (fun i => blk i = b)).card ≤ k)
    {b : β} {v : Word n} (hv : v ∈ blockCode C blk b) : v ∈ C ∧ wt v ≤ k := by
  refine ⟨(mem_blockCode.mp hv).1, le_trans (Finset.card_le_card ?_) (hblk b)⟩
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ i, supp_of_blockCode hv hi.2⟩

/-- **Parallel cost bound for intersecting codes:** `2^{Σ_b dim C(b)} ≤ |W_k|`. -/
theorem pow_sum_finrank_blockCode_le (hC : IsIntersecting C) {k : ℕ}
    (hblk : ∀ b, (univ.filter (fun i => blk i = b)).card ≤ k) :
    2 ^ (∑ b, Module.finrank (ZMod 2) (blockCode C blk b)) ≤
      (univ.filter (fun g : Word n => g ∈ C ∧ wt g ≤ k)).card := by
  by_cases hex : ∃ b₀, blockCode C blk b₀ ≠ ⊥
  · obtain ⟨b₀, hb₀⟩ := hex
    have hsum : (∑ b, Module.finrank (ZMod 2) (blockCode C blk b)) =
        Module.finrank (ZMod 2) (blockCode C blk b₀) := by
      rw [Finset.sum_eq_single b₀]
      · intro b _ hb
        have hbot : blockCode C blk b = ⊥ := by
          by_contra hne
          exact hb (blockCode_unique hC hne hb₀)
        rw [hbot, finrank_bot]
      · intro h
        exact absurd (Finset.mem_univ b₀) h
    rw [hsum, ← card_filter_mem_eq_pow]
    apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_univ v, blockCode_sub_low hblk hv.2⟩
  · push_neg at hex
    have hsum : (∑ b, Module.finrank (ZMod 2) (blockCode C blk b)) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      rw [hex b, finrank_bot]
    rw [hsum, pow_zero]
    apply Finset.card_pos.mpr
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, C.zero_mem, by simp [wt]⟩⟩

/-! ### Information sets and the direct rank -/

/-- Restriction of a word to a coordinate set `S` (zero elsewhere). -/
def restrS (S : Finset (Fin n)) : Word n →ₗ[ZMod 2] Word n where
  toFun v i := if i ∈ S then v i else 0
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- **Supports of nonzero codewords are information sets.** If `C` is intersecting and
`g ∈ C` is nonzero, every `λ ∈ C*` equals `Σ_i v_i ℓ_i` for a coefficient vector `v`
supported on `supp g`. -/
theorem exists_coeffs_of_support (hC : IsIntersecting C) {g : Word n} (hgC : g ∈ C)
    (hg : g ≠ 0) (l : Module.Dual (ZMod 2) C) :
    ∃ v : Word n, (∀ i, i ∉ univ.filter (fun i => g i ≠ 0) → v i = 0) ∧ l = lamOf C v := by
  set S := univ.filter (fun i => g i ≠ 0) with hS
  let f : C →ₗ[ZMod 2] Word n := (restrS S).comp C.subtype
  have hinj : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    by_contra hne
    have hc0 : (c : Word n) ≠ 0 := fun h => hne (Subtype.ext h)
    obtain ⟨i, hgi, hci⟩ := hC g hgC c c.2 hg hc0
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩
    have h := congrFun hc i
    change (if i ∈ S then (c : Word n) i else 0) = 0 at h
    rw [if_pos hiS] at h
    exact hci h
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective f hinj
  refine ⟨fun i => if i ∈ S then l (ρ (fun j => if i = j then 1 else 0)) else 0, ?_, ?_⟩
  · intro i hi
    show (if i ∈ S then l (ρ (fun j => if i = j then 1 else 0)) else 0) = 0
    rw [if_neg hi]
  · apply LinearMap.ext
    intro c
    rw [lamOf_apply]
    have h1 : l c = l (ρ (f c)) := by
      have h2 : ρ (f c) = c := by
        have := LinearMap.congr_fun hρ c
        simpa only [LinearMap.comp_apply, LinearMap.id_apply] using this
      rw [h2]
    rw [h1, pi_eq_sum_univ (f c), map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul, smul_eq_mul]
    show (if i ∈ S then (c : Word n) i else 0) * l (ρ (fun j => if i = j then 1 else 0)) =
      (if i ∈ S then l (ρ (fun j => if i = j then 1 else 0)) else 0) * (c : Word n) i
    by_cases hi : i ∈ S
    · rw [if_pos hi, if_pos hi, mul_comm]
    · rw [if_neg hi, if_neg hi, zero_mul, zero_mul]

theorem wt_le_of_supported {S : Finset (Fin n)} {g : Word n} (h : ∀ i, i ∉ S → g i = 0) :
    wt g ≤ S.card := by
  unfold wt
  apply Finset.card_le_card
  intro i hi
  by_contra hiS
  exact (Finset.mem_filter.mp hi).2 (h i hiS)

theorem supported_on_support (g : Word n) :
    ∀ i, i ∉ univ.filter (fun i => g i ≠ 0) → g i = 0 := by
  intro i hi
  by_contra hgi
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩)

/-- **Admissible pairs of an intersecting code** (`k ≥ d`): `B_k = W_k × C*`. -/
theorem admissible_iff_wt (hC : IsIntersecting C) {k : ℕ}
    (hd : ∃ g₀ ∈ C, g₀ ≠ 0 ∧ wt g₀ ≤ k) (a : C × Module.Dual (ZMod 2) C) :
    Admissible C k a ↔ wt (a.1 : Word n) ≤ k := by
  constructor
  · rintro ⟨S, hS, hg, _⟩
    exact le_trans (wt_le_of_supported hg) hS
  · intro hw
    by_cases h0 : (a.1 : Word n) = 0
    · obtain ⟨g₀, hg₀C, hg₀, hg₀w⟩ := hd
      obtain ⟨v, hv, hl⟩ := exists_coeffs_of_support hC hg₀C hg₀ a.2
      refine ⟨univ.filter (fun i => g₀ i ≠ 0), hg₀w, ?_, v, hv, hl⟩
      intro i _
      simp [h0]
    · obtain ⟨v, hv, hl⟩ := exists_coeffs_of_support hC a.1.2 h0 a.2
      exact ⟨univ.filter (fun i => (a.1 : Word n) i ≠ 0), hw, supported_on_support _, v, hv, hl⟩

/-- **Direct observable rank of an intersecting code** (`k ≥ d`): `R_k = |W_k| · |C*|`. -/
theorem finrank_compressedPaulis_intersecting (hC : IsIntersecting C) {k : ℕ}
    (hd : ∃ g₀ ∈ C, g₀ ≠ 0 ∧ wt g₀ ≤ k) :
    Module.finrank ℂ (Submodule.span ℂ (compressedPaulis C k)) =
      (univ.filter (fun g : C => wt (g : Word n) ≤ k)).card *
        Fintype.card (Module.Dual (ZMod 2) C) := by
  rw [finrank_compressedPaulis, Fintype.card_subtype]
  have hset : univ.filter (Admissible C k) =
      (univ.filter (fun g : C => wt (g : Word n) ≤ k)) ×ˢ
        (univ : Finset (Module.Dual (ZMod 2) C)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
    exact admissible_iff_wt hC hd a
  rw [hset, Finset.card_product, Finset.card_univ]

end

end Nightfall.GEv6.Intersecting
