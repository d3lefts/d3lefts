import GECharacterMarginals

/-! Generation and Extraction v6, Section 8 (§C of the unification note): exact direct
observable rank.

For a binary linear code `C`, `g ∈ C` and `λ ∈ C*`, the Weyl operator on `ℂ^C` is
`T_{(g,λ)} |c⟩ = (-1)^{λ(c)} |c + g⟩`.  We prove:

* `hs_weyl`, `weyl_linearIndependent`: the `|C|²` operators `T_{(g,λ)}` are
  Hilbert–Schmidt orthogonal (`⟨T_a, T_b⟩ = |C| δ_{ab}`) and linearly independent.
* `compress_pauli_eq`, `compress_pauli_zero`: compressing the physical Pauli `X^u Z^v` to
  `ℂ^C` gives `T_{(u, Σ_i v_i ℓ_i)}` if `u ∈ C` and `0` otherwise (`ℓ_i` = evaluation at `i`).
* `finrank_compressedPaulis`: the complex span of the compressed Paulis supported on at
  most `k` sites has dimension exactly
  `R_k = #{(g, λ) : ∃ S, |S| ≤ k, supp g ⊆ S, λ ∈ span{ℓ_i : i ∈ S}}`
  (span membership written with an explicit coefficient vector supported on `S`).
Finite exact statements. -/

namespace Nightfall.GEv6.WeylRank

open Finset Nightfall.GEv6.LocalMove Nightfall.GEv6.CharacterMarginals
open Classical

noncomputable section

variable {n : ℕ} (C : Submodule (ZMod 2) (Word n))

instance dualFintype : Fintype (Module.Dual (ZMod 2) C) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun f : Module.Dual (ZMod 2) C => (f : C → ZMod 2))
    DFunLike.coe_injective)

/-- The Weyl operator `T_{(g,λ)}` on `ℂ^C`. -/
def weylT (g : C) (l : Module.Dual (ZMod 2) C) : Matrix C C ℂ :=
  fun p q => if p = q + g then sgn (l q) else 0

/-- Hilbert–Schmidt pairing `tr(A† B)`. -/
def hs (A B : Matrix C C ℂ) : ℂ := ∑ p, ∑ q, star (A p q) * B p q

/-- The pairing as a linear functional in its second argument. -/
def hsL (A : Matrix C C ℂ) : Matrix C C ℂ →ₗ[ℂ] ℂ where
  toFun B := hs C A B
  map_add' B B' := by
    simp only [hs, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' z B := by
    simp only [hs, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))

theorem hsL_apply (A B : Matrix C C ℂ) : hsL C A B = hs C A B := rfl

theorem star_sgn (a : ZMod 2) : star (sgn a) = sgn a := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn, one_ne_zero_z2]

theorem sgn_add_one (a : ZMod 2) : sgn (a + 1) = - sgn a := by
  rw [sgn_add]
  simp [sgn, one_ne_zero_z2]

theorem sgn_mul (a b : ZMod 2) : sgn a * sgn b = sgn (a - b) := by
  rw [← sgn_add, sub_eq_add_z2]

/-- Character orthogonality on `C`. -/
theorem charSum (ν : Module.Dual (ZMod 2) C) :
    ∑ q : C, sgn (ν q) = if ν = 0 then (Fintype.card C : ℂ) else 0 := by
  by_cases hν : ν = 0
  · subst hν
    simp [sgn]
  · rw [if_neg hν]
    obtain ⟨q0, hq0⟩ : ∃ q0, ν q0 ≠ 0 := by
      by_contra h
      push_neg at h
      exact hν (LinearMap.ext h)
    have h1 : ν q0 = 1 := by
      rcases zmod2_cases (ν q0) with h | h
      · exact absurd h hq0
      · exact h
    have hS : ∑ q : C, sgn (ν q) = - ∑ q : C, sgn (ν q) := by
      calc ∑ q : C, sgn (ν q) = ∑ q : C, sgn (ν (q + q0)) :=
            (Equiv.sum_comp (Equiv.addRight q0) (fun q => sgn (ν q))).symm
        _ = ∑ q : C, - sgn (ν q) :=
            Finset.sum_congr rfl (fun q _ => by rw [map_add, h1, sgn_add_one])
        _ = - ∑ q : C, sgn (ν q) := by rw [Finset.sum_neg_distrib]
    linear_combination hS / 2

/-- **Hilbert–Schmidt orthogonality** `⟨T_{(g,λ)}, T_{(h,μ)}⟩ = |C| δ`. -/
theorem hs_weyl (g h : C) (l m : Module.Dual (ZMod 2) C) :
    hs C (weylT C g l) (weylT C h m) =
      if g = h ∧ l = m then (Fintype.card C : ℂ) else 0 := by
  unfold hs
  rw [Finset.sum_comm]
  have hin : ∀ q : C, (∑ p : C, star (weylT C g l p q) * weylT C h m p q) =
      if g = h then sgn ((l - m) q) else 0 := by
    intro q
    rw [Finset.sum_eq_single (q + g)]
    · show star (if q + g = q + g then sgn (l q) else 0) *
          (if q + g = q + h then sgn (m q) else 0) = _
      rw [if_pos rfl, star_sgn]
      by_cases hgh : g = h
      · rw [if_pos hgh, ← hgh, if_pos rfl, LinearMap.sub_apply, sgn_mul]
      · have hne : ¬ (q + g = q + h) := fun e => hgh (add_left_cancel e)
        rw [if_neg hne, if_neg hgh, mul_zero]
    · intro p _ hp
      simp only [weylT, if_neg hp, star_zero, zero_mul]
    · intro hq
      exact absurd (Finset.mem_univ _) hq
  rw [Finset.sum_congr rfl (fun q _ => hin q)]
  by_cases hgh : g = h
  · simp only [if_pos hgh]
    rw [charSum]
    simp only [sub_eq_zero]
    by_cases hlm : l = m
    · rw [if_pos hlm, if_pos (And.intro hgh hlm)]
    · rw [if_neg hlm, if_neg (show ¬ (g = h ∧ l = m) from fun h' => hlm h'.2)]
  · simp only [if_neg hgh, Finset.sum_const_zero]
    rw [if_neg (show ¬ (g = h ∧ l = m) from fun h' => hgh h'.1)]

/-- **Linear independence of the `|C|²` Weyl operators.** -/
theorem weyl_linearIndependent :
    LinearIndependent ℂ (fun a : C × Module.Dual (ZMod 2) C => weylT C a.1 a.2) := by
  rw [linearIndependent_iff']
  intro s c hsum a ha
  have h := congrArg (hsL C (weylT C a.1 a.2)) hsum
  rw [map_sum, map_zero] at h
  simp only [map_smul, smul_eq_mul, hsL_apply, hs_weyl] at h
  rw [Finset.sum_eq_single a] at h
  · rw [if_pos (And.intro rfl rfl)] at h
    have hc : (Fintype.card C : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact (mul_eq_zero.mp h).resolve_right hc
  · intro b _ hb
    rw [if_neg (show ¬ (a.1 = b.1 ∧ a.2 = b.2) from
      fun h' => hb (Prod.ext h'.1.symm h'.2.symm)), mul_zero]
  · intro h'
    exact absurd ha h'

/-! ### Compressed Paulis -/

/-- Coordinate evaluation `ℓ_i ∈ C*`. -/
def ell (i : Fin n) : Module.Dual (ZMod 2) C :=
  (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin n => ZMod 2) i).comp C.subtype

/-- `Σ_i v_i ℓ_i ∈ C*`. -/
def lamOf (v : Word n) : Module.Dual (ZMod 2) C := ∑ i, v i • ell C i

theorem lamOf_apply (v : Word n) (q : C) : lamOf C v q = ∑ i, v i * (q : Word n) i := by
  simp [lamOf, ell]

/-- The physical Pauli `X^u Z^v` on `ℂ^{F₂ⁿ}`: `⟨x| X^u Z^v |y⟩ = [x = y + u] (-1)^{v·y}`. -/
def pauliFull (u v : Word n) : Matrix (Word n) (Word n) ℂ :=
  fun x y => if x = y + u then sgn (∑ i, v i * y i) else 0

/-- Compression to the code space `ℂ^C`. -/
def compressM (M : Matrix (Word n) (Word n) ℂ) : Matrix C C ℂ := fun p q => M p.1 q.1

theorem compress_pauli_eq (u v : Word n) (hu : u ∈ C) :
    compressM C (pauliFull u v) = weylT C ⟨u, hu⟩ (lamOf C v) := by
  refine Matrix.ext (fun p q => ?_)
  show (if (p : Word n) = (q : Word n) + u then sgn (∑ i, v i * (q : Word n) i) else 0) =
    (if p = q + ⟨u, hu⟩ then sgn (lamOf C v q) else 0)
  rw [lamOf_apply]
  by_cases h : p = q + ⟨u, hu⟩
  · rw [if_pos h, if_pos (show (p : Word n) = (q : Word n) + u from congrArg Subtype.val h)]
  · rw [if_neg h, if_neg (show ¬ ((p : Word n) = (q : Word n) + u) from
      fun h' => h (Subtype.ext h'))]

theorem compress_pauli_zero (u v : Word n) (hu : u ∉ C) :
    compressM C (pauliFull u v) = 0 := by
  refine Matrix.ext (fun p q => ?_)
  show (if (p : Word n) = (q : Word n) + u then sgn (∑ i, v i * (q : Word n) i) else 0) = 0
  rw [if_neg]
  intro h
  apply hu
  have e : u = (p : Word n) - q := by
    rw [h]
    abel
  rw [e]
  exact C.sub_mem p.2 q.2

/-- Operators of cost at most `k`: some `S` with `|S| ≤ k` contains `supp g` and
`λ = Σ_{i ∈ S} v_i ℓ_i`. -/
def Admissible (k : ℕ) (a : C × Module.Dual (ZMod 2) C) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧ (∀ i, i ∉ S → (a.1 : Word n) i = 0) ∧
    ∃ v : Word n, (∀ i, i ∉ S → v i = 0) ∧ a.2 = lamOf C v

/-- Compressions of the physical Paulis supported on at most `k` sites. -/
def compressedPaulis (k : ℕ) : Set (Matrix C C ℂ) :=
  {M | ∃ S : Finset (Fin n), S.card ≤ k ∧ ∃ u v : Word n, (∀ i, i ∉ S → u i = 0) ∧
    (∀ i, i ∉ S → v i = 0) ∧ M = compressM C (pauliFull u v)}

theorem span_compressedPaulis_eq (k : ℕ) :
    Submodule.span ℂ (compressedPaulis C k) =
      Submodule.span ℂ (Set.range (fun a : {a // Admissible C k a} => weylT C a.1.1 a.1.2)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro M ⟨S, hS, u, v, hu, hv, rfl⟩
    by_cases huC : u ∈ C
    · rw [compress_pauli_eq C u v huC]
      apply Submodule.subset_span
      exact ⟨⟨(⟨u, huC⟩, lamOf C v), ⟨S, hS, hu, v, hv, rfl⟩⟩, rfl⟩
    · rw [compress_pauli_zero C u v huC]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro M ⟨⟨a, S, hS, hg, v, hv, hl⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨S, hS, (a.1 : Word n), v, hg, hv, ?_⟩
    show weylT C a.1 a.2 = compressM C (pauliFull (a.1 : Word n) v)
    rw [compress_pauli_eq C (a.1 : Word n) v a.1.2, hl]

/-- **Exact direct observable rank.** The compressed Paulis supported on at most `k`
sites span a complex space of dimension exactly `R_k = #{admissible (g, λ)}`. -/
theorem finrank_compressedPaulis (k : ℕ) :
    Module.finrank ℂ (Submodule.span ℂ (compressedPaulis C k)) =
      Fintype.card {a // Admissible C k a} := by
  rw [span_compressedPaulis_eq]
  exact finrank_span_eq_card ((weyl_linearIndependent C).comp Subtype.val Subtype.val_injective)

end

end Nightfall.GEv6.WeylRank
