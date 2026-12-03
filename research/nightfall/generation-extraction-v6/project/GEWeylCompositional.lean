import GEWeylRank

/-! Generation and Extraction v6, Section 8 (§D of the unification note): compositional
observable filtration.

`L_k` is the complex span of the compressed Paulis supported on at most `k` sites (the
direct observable span, `GEWeylRank`).  `L_k^t` (submodule power in the matrix algebra)
is the span of products of `t` members of `L_k`; since the identity `T_{(0,0)}` lies in
`L_k`, this is the span of products of at most `t` members.

* `weyl_mul`: `T_{(g,λ)} T_{(h,μ)} = (-1)^{λ(h)} T_{(g+h, λ+μ)}`.
* `pow_span_eq`: `L_k^t = span{T_a : a ∈ t B_k}` with `t B_k` the `t`-fold sumset of the
  admissible pairs (`sumset`).
* `finrank_pow_span`: `dim L_k^t = |t B_k|` exactly.
Algebraic span dimensions only; no circuit or query claim. -/

namespace Nightfall.GEv6.WeylRank

open Finset Pointwise Classical Nightfall.GEv6.LocalMove Nightfall.GEv6.CharacterMarginals

noncomputable section

variable {n : ℕ} (C : Submodule (ZMod 2) (Word n))

theorem weyl_zero : weylT C 0 0 = 1 := by
  refine Matrix.ext (fun p q => ?_)
  simp [weylT, Matrix.one_apply, sgn]

/-- **Weyl multiplication rule.** -/
theorem weyl_mul (g h : C) (l m : Module.Dual (ZMod 2) C) :
    weylT C g l * weylT C h m = sgn (l h) • weylT C (g + h) (l + m) := by
  refine Matrix.ext (fun p r => ?_)
  rw [Matrix.mul_apply, Finset.sum_eq_single (r + h)]
  · show (if p = (r + h) + g then sgn (l (r + h)) else 0) *
        (if r + h = r + h then sgn (m r) else 0) = (sgn (l h) • weylT C (g + h) (l + m)) p r
    rw [if_pos rfl, Matrix.smul_apply, smul_eq_mul]
    show _ = sgn (l h) * (if p = r + (g + h) then sgn ((l + m) r) else 0)
    have e : r + h + g = r + (g + h) := by abel
    rw [e]
    by_cases hp : p = r + (g + h)
    · rw [if_pos hp, if_pos hp, map_add, sgn_add, LinearMap.add_apply, sgn_add]
      ring
    · rw [if_neg hp, if_neg hp]
      ring
  · intro q _ hq
    show (if p = q + g then sgn (l q) else 0) * (if q = r + h then sgn (m r) else 0) = 0
    rw [if_neg hq, mul_zero]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- Admissible pairs `B_k` as a finite set. -/
def adm (k : ℕ) : Finset (C × Module.Dual (ZMod 2) C) := univ.filter (Admissible C k)

/-- The `t`-fold sumset `t B_k` (with `0 B_k = {(0,0)}`). -/
def sumset (k : ℕ) : ℕ → Finset (C × Module.Dual (ZMod 2) C)
  | 0 => {(0, 0)}
  | t + 1 => ((sumset k t) ×ˢ adm C k).image (fun ab => ab.1 + ab.2)

/-- Weyl operators indexed by a finite set of pairs. -/
def rangeOf (S : Finset (C × Module.Dual (ZMod 2) C)) : Set (Matrix C C ℂ) :=
  Set.range (fun c : S => weylT C c.1.1 c.1.2)

theorem range_adm (k : ℕ) :
    Set.range (fun a : {a // Admissible C k a} => weylT C a.1.1 a.1.2) = rangeOf C (adm C k) := by
  ext M
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    exact ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩, rfl⟩
  · rintro ⟨⟨a, ha⟩, rfl⟩
    exact ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, rfl⟩

theorem span_mul_rangeOf (k : ℕ) (S : Finset (C × Module.Dual (ZMod 2) C)) :
    Submodule.span ℂ (rangeOf C S) * Submodule.span ℂ (rangeOf C (adm C k)) =
      Submodule.span ℂ (rangeOf C ((S ×ˢ adm C k).image (fun ab => ab.1 + ab.2))) := by
  rw [Submodule.span_mul_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨y, ⟨a, rfl⟩, z, ⟨b, rfl⟩, rfl⟩ := Set.mem_mul.mp hx
    rw [weyl_mul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨⟨a.1 + b.1, Finset.mem_image.mpr
      ⟨(a.1, b.1), Finset.mem_product.mpr ⟨a.2, b.2⟩, rfl⟩⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨⟨c, hc⟩, rfl⟩
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have e : weylT C (a.1 + b.1) (a.2 + b.2) =
        sgn (a.2 b.1) • (weylT C a.1 a.2 * weylT C b.1 b.2) := by
      rw [weyl_mul, smul_smul, sgn_mul_self, one_smul]
    show weylT C (a.1 + b.1) (a.2 + b.2) ∈ _
    rw [e]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact Set.mul_mem_mul ⟨⟨a, ha⟩, rfl⟩ ⟨⟨b, hb⟩, rfl⟩

/-- **Compositional filtration as Weyl spans:** `L_k^t = span{T_a : a ∈ t B_k}`. -/
theorem pow_span_eq (k : ℕ) : ∀ t : ℕ,
    (Submodule.span ℂ (compressedPaulis C k)) ^ t = Submodule.span ℂ (rangeOf C (sumset C k t))
  | 0 => by
    rw [pow_zero, Submodule.one_eq_span]
    congr 1
    ext M
    simp only [Set.mem_singleton_iff, rangeOf, Set.mem_range]
    constructor
    · rintro rfl
      exact ⟨⟨(0, 0), by simp [sumset]⟩, weyl_zero C⟩
    · rintro ⟨⟨c, hc⟩, rfl⟩
      have hc0 : c = (0, 0) := by simpa [sumset] using hc
      subst hc0
      exact weyl_zero C
  | t + 1 => by
    rw [pow_succ, pow_span_eq k t, span_compressedPaulis_eq, range_adm, span_mul_rangeOf, sumset]

/-- **Exact compositional rank:** `dim L_k^t = |t B_k|`. -/
theorem finrank_pow_span (k t : ℕ) :
    Module.finrank ℂ ↥((Submodule.span ℂ (compressedPaulis C k)) ^ t :
      Submodule ℂ (Matrix C C ℂ)) = (sumset C k t).card := by
  rw [pow_span_eq]
  exact (finrank_span_eq_card ((weyl_linearIndependent C).comp
    (Subtype.val : ↥(sumset C k t) → C × Module.Dual (ZMod 2) C) Subtype.val_injective)).trans
    (Fintype.card_coe _)

end

end Nightfall.GEv6.WeylRank
