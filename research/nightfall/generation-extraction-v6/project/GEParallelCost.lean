import GELocalMoveDim

/-! Generation and Extraction v6, Section 8: exact parallel-generation cost.

Fix a binary linear code `C ≤ F₂ⁿ` and a partition of the coordinates into blocks, given
by a block label `blk : Fin n → β`.  `C(b)` is the subcode supported in block `b`, and
`D = ⊕_b C(b)` is the set of words all of whose block restrictions are codewords.

* `finrank_parSub`: `dim D = Σ_b dim C(b)` (the sum is direct).
* `sum_finrank_blockCode_le`: if every block has at most `k` coordinates then
  `Σ_b dim C(b) ≤ A_k = dim V_k`; hence `P_k ≤ A_k` and the overlap gap is nonnegative.
* Converse (support): if, conditional on `W = w`, the blocks of `X` are independent
  (product-form law) and `X` is supported in a coset of `C`, then the conditional
  support has at most `2^{Σ_b dim C(b)}` points (`parallel_support_bound`).
* Achievability: for uniform `X` on `C`, the coset label `W = X mod D` has
  `H(W) = (r - Σ_b dim C(b)) log 2` (`parallel_label_entropy`), and the conditional
  law of `X` given `W` is a product over blocks (`coset_indicator_factorizes`).
Finite exact statements; no query or quantum claim. -/

namespace Nightfall.GEv6.Parallel

open Finset Real Nightfall.GEv6.LocalMove

variable {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

/-- Restriction of a word to block `b` (zero elsewhere). -/
def mask (blk : Fin n → β) (b : β) : Word n →ₗ[ZMod 2] Word n where
  toFun v i := if blk i = b then v i else 0
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem mask_apply (blk : Fin n → β) (b : β) (v : Word n) (i : Fin n) :
    mask blk b v i = if blk i = b then v i else 0 := rfl

theorem sum_mask (blk : Fin n → β) (v : Word n) : ∑ b, mask blk b v = v := by
  funext i
  simp [Finset.sum_apply, mask_apply]

theorem mask_mask_self (blk : Fin n → β) (b : β) (v : Word n) :
    mask blk b (mask blk b v) = mask blk b v := by
  funext i
  simp only [mask_apply]
  split_ifs <;> rfl

theorem mask_mask_ne (blk : Fin n → β) {b b' : β} (h : b ≠ b') (v : Word n) :
    mask blk b' (mask blk b v) = 0 := by
  funext i
  simp only [mask_apply, Pi.zero_apply]
  by_cases h1 : blk i = b'
  · have h2 : ¬ blk i = b := fun h2 => h (h2.symm.trans h1)
    rw [if_pos h1, if_neg h2]
  · rw [if_neg h1]

/-- Words whose restriction to every block is a codeword: `D = ⊕_b C(b)`. -/
def parSub (C : Submodule (ZMod 2) (Word n)) (blk : Fin n → β) : Submodule (ZMod 2) (Word n) :=
  ⨅ b, C.comap (mask blk b)

theorem mem_parSub {C : Submodule (ZMod 2) (Word n)} {blk : Fin n → β} {v : Word n} :
    v ∈ parSub C blk ↔ ∀ b, mask blk b v ∈ C := by
  simp [parSub, Submodule.mem_iInf, Submodule.mem_comap]

/-- `C(b)`: codewords supported in block `b`. -/
def blockCode (C : Submodule (ZMod 2) (Word n)) (blk : Fin n → β) (b : β) :
    Submodule (ZMod 2) (Word n) :=
  C ⊓ LinearMap.ker (mask blk b - LinearMap.id)

theorem mem_blockCode {C : Submodule (ZMod 2) (Word n)} {blk : Fin n → β} {b : β}
    {v : Word n} : v ∈ blockCode C blk b ↔ v ∈ C ∧ mask blk b v = v := by
  simp only [blockCode, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]

variable {C : Submodule (ZMod 2) (Word n)} {blk : Fin n → β}

theorem parSub_le : parSub C blk ≤ C := by
  intro v hv
  rw [← sum_mask blk v]
  exact Submodule.sum_mem _ (fun b _ => (mem_parSub.mp hv) b)

theorem mask_sum_of_supported (c : ∀ b, blockCode C blk b) (b' : β) :
    mask blk b' (∑ b, (c b : Word n)) = c b' := by
  rw [map_sum, Finset.sum_eq_single b']
  · exact (mem_blockCode.mp (c b').2).2
  · intro b _ hb
    have hc : mask blk b (c b : Word n) = c b := (mem_blockCode.mp (c b).2).2
    rw [← hc, mask_mask_ne blk hb]
  · intro h
    exact absurd (Finset.mem_univ b') h

variable (C blk)

/-- The direct-sum decomposition `D ≃ Π_b C(b)`. -/
def parEquiv : parSub C blk ≃ₗ[ZMod 2] (∀ b, blockCode C blk b) where
  toFun v := fun b =>
    ⟨mask blk b v, mem_blockCode.mpr ⟨(mem_parSub.mp v.2) b, mask_mask_self blk b v⟩⟩
  invFun c := ⟨∑ b, (c b : Word n), mem_parSub.mpr (fun b' => by
    rw [mask_sum_of_supported]
    exact (mem_blockCode.mp (c b').2).1)⟩
  map_add' v w := by
    funext b
    apply Subtype.ext
    simp [map_add]
  map_smul' a v := by
    funext b
    apply Subtype.ext
    simp [map_smul]
  left_inv v := by
    apply Subtype.ext
    show ∑ b, mask blk b (v : Word n) = v
    exact sum_mask blk v
  right_inv c := by
    funext b
    apply Subtype.ext
    show mask blk b (∑ b, (c b : Word n)) = c b
    exact mask_sum_of_supported c b

/-- **The block sum is direct:** `dim D = Σ_b dim C(b)`. -/
theorem finrank_parSub :
    Module.finrank (ZMod 2) (parSub C blk) =
      ∑ b, Module.finrank (ZMod 2) (blockCode C blk b) := by
  rw [(parEquiv C blk).finrank_eq]
  first
    | exact Module.finrank_pi_fintype (ZMod 2)
    | exact Module.finrank_pi_fintype
    | simp

variable {C blk}

/-- Blocks of size at most `k` give `D ≤ V_k`. -/
theorem parSub_le_lowSpan {k : ℕ} (hblk : ∀ b, (univ.filter (fun i => blk i = b)).card ≤ k) :
    parSub C blk ≤ lowSpan C k := by
  intro v hv
  rw [← sum_mask blk v]
  refine Submodule.sum_mem _ (fun b _ => Submodule.subset_span ?_)
  have hsub : univ.filter (fun i => mask blk b v i ≠ 0) ⊆ univ.filter (fun i => blk i = b) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ i, ?_⟩
    by_contra h
    apply hi.2
    rw [mask_apply, if_neg h]
  have hw : wt (mask blk b v) ≤ k := le_trans (Finset.card_le_card hsub) (hblk b)
  exact And.intro ((mem_parSub.mp hv) b) hw

/-- **Overlap gap is nonnegative:** for every partition into blocks of size at most `k`,
`Σ_b dim C(b) ≤ A_k`.  Taking the maximum over partitions gives `P_k ≤ A_k`. -/
theorem sum_finrank_blockCode_le {k : ℕ}
    (hblk : ∀ b, (univ.filter (fun i => blk i = b)).card ≤ k) :
    ∑ b, Module.finrank (ZMod 2) (blockCode C blk b) ≤
      Module.finrank (ZMod 2) (lowSpan C k) := by
  rw [← finrank_parSub]
  exact Submodule.finrank_mono (parSub_le_lowSpan hblk)

/-! ### Converse: product-form conditional support -/

/-- Take block `b` from `z` and all other coordinates from `z'`. -/
def hybrid (blk : Fin n → β) (b : β) (z z' : Word n) : Word n :=
  fun i => if blk i = b then z i else z' i

/-- A set inside a coset of `C` that is closed under block hybrids has all its differences
in `D = ⊕_b C(b)`. -/
theorem sub_mem_parSub_of_hybrid {R : Set (Word n)} {x : Word n}
    (hR : ∀ z ∈ R, z - x ∈ C) (hhyb : ∀ z ∈ R, ∀ z' ∈ R, ∀ b, hybrid blk b z z' ∈ R)
    {z z' : Word n} (hz : z ∈ R) (hz' : z' ∈ R) : z - z' ∈ parSub C blk := by
  rw [mem_parSub]
  intro b
  have e : mask blk b (z - z') = (hybrid blk b z z' - x) - (z' - x) := by
    funext i
    simp only [mask_apply, hybrid, Pi.sub_apply]
    split_ifs <;> abel
  rw [e]
  exact C.sub_mem (hR _ (hhyb z hz z' hz' b)) (hR z' hz')

/-- Hence such a set has at most `2^{Σ_b dim C(b)}` points. -/
theorem card_le_of_hybrid (R : Finset (Word n)) {x : Word n}
    (hR : ∀ z ∈ R, z - x ∈ C) (hhyb : ∀ z ∈ R, ∀ z' ∈ R, ∀ b, hybrid blk b z z' ∈ R) :
    R.card ≤ 2 ^ ∑ b, Module.finrank (ZMod 2) (blockCode C blk b) := by
  classical
  rcases R.eq_empty_or_nonempty with h | ⟨z₀, hz₀⟩
  · simp [h]
  · rw [← finrank_parSub, ← card_filter_mem_eq_pow,
      ← Finset.card_image_of_injective R (sub_left_injective (b := z₀))]
    apply Finset.card_le_card
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact sub_mem_parSub_of_hybrid (R := (↑R : Set (Word n))) hR hhyb hz hz₀

/-- A product-form law over blocks (each factor depends only on its block) has a
hybrid-closed support. -/
theorem product_support_hybrid (q : β → Word n → ℝ) (hq : ∀ b z, 0 ≤ q b z)
    (hloc : ∀ b z z', (∀ i, blk i = b → z i = z' i) → q b z = q b z')
    {z z' : Word n} (hz : 0 < ∏ b, q b z) (hz' : 0 < ∏ b, q b z') (b₀ : β) :
    0 < ∏ b, q b (hybrid blk b₀ z z') := by
  have pos_of : ∀ w, 0 < ∏ b, q b w → ∀ b, 0 < q b w := by
    intro w hw b
    rcases (hq b w).lt_or_eq with h | h
    · exact h
    · exact absurd (Finset.prod_eq_zero (Finset.mem_univ b) h.symm) hw.ne'
  apply Finset.prod_pos
  intro b _
  by_cases hb : b = b₀
  · subst hb
    rw [hloc b (hybrid blk b z z') z (fun i hi => by simp [hybrid, hi])]
    exact pos_of z hz b
  · rw [hloc b (hybrid blk b₀ z z') z' (fun i hi => by simp [hybrid, hi, hb])]
    exact pos_of z' hz' b

/-- **Parallel-generation converse (support form).** If, given `W = w`, the law of `X` is
a product over blocks and is supported in a coset `x + C`, then its support has at most
`2^{Σ_b dim C(b)}` points; hence `H(X | W = w) ≤ (Σ_b dim C(b)) log 2 ≤ P_k log 2`. -/
theorem parallel_support_bound (q : β → Word n → ℝ) (hq : ∀ b z, 0 ≤ q b z)
    (hloc : ∀ b z z', (∀ i, blk i = b → z i = z' i) → q b z = q b z') {x : Word n}
    (hsupp : ∀ z, 0 < ∏ b, q b z → z - x ∈ C) :
    (univ.filter (fun z => 0 < ∏ b, q b z)).card ≤
      2 ^ ∑ b, Module.finrank (ZMod 2) (blockCode C blk b) := by
  apply card_le_of_hybrid (x := x)
  · intro z hz
    exact hsupp z (Finset.mem_filter.mp hz).2
  · intro z hz z' hz' b
    rw [Finset.mem_filter] at hz hz' ⊢
    exact ⟨Finset.mem_univ _, product_support_hybrid q hq hloc hz.2 hz'.2 b⟩

/-! ### Achievability -/

open Classical in
/-- The coset `x + D` is a product over blocks: its indicator factorizes into block
indicators, each depending only on the coordinates in its block. -/
theorem coset_indicator_factorizes (x z : Word n) :
    (if z - x ∈ parSub C blk then (1 : ℝ) else 0) =
      ∏ b, (if mask blk b (z - x) ∈ C then (1 : ℝ) else 0) := by
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  exact if_congr mem_parSub rfl rfl

theorem mask_local (b : β) {z z' : Word n} (h : ∀ i, blk i = b → z i = z' i) (x : Word n) :
    mask blk b (z - x) = mask blk b (z' - x) := by
  funext i
  simp only [mask_apply, Pi.sub_apply]
  split_ifs with hi
  · rw [h i hi]
  · rfl

theorem card_translate (D : Submodule (ZMod 2) (Word n)) (x : Word n) [DecidablePred (· ∈ D)] :
    (univ.filter (fun y => y - x ∈ D)).card = (univ.filter (fun v : Word n => v ∈ D)).card := by
  refine Finset.card_bij (fun y _ => y - x) ?_ ?_ ?_
  · intro y hy
    simpa using hy
  · intro y₁ _ y₂ _ h
    exact sub_left_injective h
  · intro v hv
    refine ⟨x + v, ?_, ?_⟩
    · have e : x + v - x = v := by abel
      simpa [e] using hv
    · show x + v - x = v
      abel

open Classical in
/-- Uniform `X` on `C` and the coset label `W = X mod D` for any `D ≤ C`:
`H(W) = (dim C - dim D) log 2` nats. -/
theorem coset_label_entropy (D : Submodule (ZMod 2) (Word n)) (hD : D ≤ C) :
    ∑ c ∈ (codeSet C).image (fun y => (Submodule.Quotient.mk y : Word n ⧸ D)),
        negMulLog ((((codeSet C).filter
          (fun y => (Submodule.Quotient.mk y : Word n ⧸ D) = c)).card : ℝ) / (codeSet C).card) =
      ((Module.finrank (ZMod 2) C : ℝ) - Module.finrank (ZMod 2) D) * log 2 := by
  have hfib : ∀ x ∈ codeSet C,
      ((codeSet C).filter (fun y => (Submodule.Quotient.mk y : Word n ⧸ D) =
        Submodule.Quotient.mk x)).card = 2 ^ Module.finrank (ZMod 2) D := by
    intro x hx
    have hxC : x ∈ C := (Finset.mem_filter.mp hx).2
    have hset : (codeSet C).filter (fun y => (Submodule.Quotient.mk y : Word n ⧸ D) =
        Submodule.Quotient.mk x) = univ.filter (fun y => y - x ∈ D) := by
      ext y
      simp only [codeSet, Finset.mem_filter, Finset.mem_univ, true_and, Submodule.Quotient.eq]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        refine ⟨?_, h⟩
        have e : y = (y - x) + x := by abel
        rw [e]
        exact C.add_mem (hD h) hxC
    rw [hset, card_translate D x, card_filter_mem_eq_pow]
  have hH := uniform_label_entropy (codeSet C) (fun y => (Submodule.Quotient.mk y : Word n ⧸ D))
    (2 ^ Module.finrank (ZMod 2) D) (by positivity) ⟨0, by simp [codeSet]⟩ hfib
  rw [hH, card_codeSet_eq_pow]
  push_cast
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [Real.log_div (pow_ne_zero _ h2) (pow_ne_zero _ h2), Real.log_pow, Real.log_pow]
  ring

open Classical in
/-- **Parallel-generation achievability.** With `W = X mod ⊕_b C(b)` for uniform `X` on
`C`: `I(X;W) = H(W) = (r - Σ_b dim C(b)) log 2`.  For a partition attaining `P_k` this is
`(r - P_k) log 2`. -/
theorem parallel_label_entropy :
    ∑ c ∈ (codeSet C).image (fun y => (Submodule.Quotient.mk y : Word n ⧸ parSub C blk)),
        negMulLog ((((codeSet C).filter
          (fun y => (Submodule.Quotient.mk y : Word n ⧸ parSub C blk) = c)).card : ℝ) /
            (codeSet C).card) =
      ((Module.finrank (ZMod 2) C : ℝ) -
        ∑ b, (Module.finrank (ZMod 2) (blockCode C blk b) : ℝ)) * log 2 := by
  rw [coset_label_entropy (parSub C blk) parSub_le, finrank_parSub, Nat.cast_sum]

end Nightfall.GEv6.Parallel
