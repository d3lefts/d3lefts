import GECompressedCenter
import GECharacterMarginals

/-! §8.4: the dimension of the generated algebra, not the direct
observable span. Index its free matrix entries by ordered pairs in
the same support component. For a code the pairs are in bijection with
a starting codeword and an element of the low-word span. -/
namespace Nightfall.GEv6.BlockAlgebraDim
open Finset Nightfall.GEv6
open Nightfall.GEv6.CompressedCenter
open Nightfall.GEv6.LocalMove
open Classical
noncomputable section

section General
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable (Ω : Finset (∀ i, A i)) (k : ℕ)

abbrev Entry := {p : Pt Ω × Pt Ω // Reach Ω k p.1 p.2}

def blockEntryEquiv : blockSub Ω k ≃ₗ[ℂ] (Entry Ω k → ℂ) where
  toFun M p := M.val p.val.1 p.val.2
  invFun f := ⟨fun a b => if h : Reach Ω k a b then f ⟨(a,b),h⟩ else 0,
    by
      intro a b h
      exact dif_neg h⟩
  left_inv M := by
    apply Subtype.ext
    ext a b
    change (if h : Reach Ω k a b then M.val a b else 0) = M.val a b
    by_cases h : Reach Ω k a b
    · rw [dif_pos h]
    · rw [dif_neg h]
      exact (M.property a b h).symm
  right_inv f := by
    funext p
    change (if h : Reach Ω k p.val.1 p.val.2 then f ⟨p.val,h⟩ else 0) = f p
    rw [dif_pos p.property]
  map_add' M N := by funext p; rfl
  map_smul' c M := by funext p; rfl

theorem block_finrank :
    Module.finrank ℂ (blockSub Ω k) = Fintype.card (Entry Ω k) := by
  rw [(blockEntryEquiv Ω k).finrank_eq]
  simp

theorem genAlg_finrank (hk : 1 ≤ k) :
    Module.finrank ℂ (genAlg Ω k) = Fintype.card (Entry Ω k) := by
  rw [genAlg_eq_block hk,block_finrank]

end General

section Code
variable {n : ℕ} (C : Submodule (ZMod 2) (Word n)) (k : ℕ)

theorem edge_eq_move :
    SupportCommon.Edge (↑(codeSet C) : Set (Word n)) k = Move C k := by
  funext x y
  apply propext
  simp only [SupportCommon.Edge,Move,Finset.mem_coe,CharacterMarginals.mem_codeSet,
    SupportCommon.diffCount,LocalMove.diffCount]

theorem code_reach_iff (a b : Pt (codeSet C)) :
    Reach (codeSet C) k a b ↔ b.val-a.val ∈ lowSpan C k := by
  change Relation.ReflTransGen (SupportCommon.Edge (↑(codeSet C) : Set (Word n)) k)
    a.val b.val ↔ _
  rw [edge_eq_move]
  exact LocalMove.reach_iff (CharacterMarginals.mem_codeSet.mp a.property)

def codePointEquiv : Pt (codeSet C) ≃ C where
  toFun a := ⟨a.val,CharacterMarginals.mem_codeSet.mp a.property⟩
  invFun a := ⟨a.val,CharacterMarginals.mem_codeSet.mpr a.property⟩
  left_inv a := by apply Subtype.ext; rfl
  right_inv a := by apply Subtype.ext; rfl

def codeEntryEquiv : Entry (codeSet C) k ≃ C × lowSpan C k where
  toFun p := (codePointEquiv C p.val.1,
    ⟨p.val.2.val-p.val.1.val,(code_reach_iff C k _ _).mp p.property⟩)
  invFun p := by
    let a := (codePointEquiv C).symm p.1
    let b : Pt (codeSet C) := ⟨p.1.val+p.2.val,CharacterMarginals.mem_codeSet.mpr
      (C.add_mem p.1.property (lowSpan_le C k p.2.property))⟩
    refine ⟨(a,b),(code_reach_iff C k a b).mpr ?_⟩
    change p.1.val+p.2.val-p.1.val ∈ lowSpan C k
    have he : p.1.val+p.2.val-p.1.val=p.2.val := by abel
    rw [he]
    exact p.2.property
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      change p.val.1.val+(p.val.2.val-p.val.1.val)=p.val.2.val
      abel
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      change p.1.val+p.2.val-p.1.val=p.2.val
      abel

/-- The exact dimension of the complex generated local algebra is
|C| times |V_k|, not the direct marginal rank. -/
theorem code_genAlg_dimension (hk : 1 ≤ k) :
    Module.finrank ℂ (genAlg (codeSet C) k) =
      Fintype.card C * Fintype.card (lowSpan C k) := by
  rw [genAlg_finrank _ _ hk,Fintype.card_congr (codeEntryEquiv C k),Fintype.card_prod]

theorem code_genAlg_dimension_pow (hk : 1 ≤ k) :
    Module.finrank ℂ (genAlg (codeSet C) k) =
      2 ^ (Module.finrank (ZMod 2) C + Module.finrank (ZMod 2) (lowSpan C k)) := by
  rw [code_genAlg_dimension C k hk]
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := C), ZMod.card,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := lowSpan C k), ZMod.card,pow_add]

end Code
end
end Nightfall.GEv6.BlockAlgebraDim
