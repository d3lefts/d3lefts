import GEBentAffineLower
import GEAffinePosterior
import GECharacterClassCount
import Mathlib.FieldTheory.Finiteness

namespace Nightfall.GEv6.OneQuery
open Finset Nightfall.StructuralInformation.T2UniformParseval
open Nightfall.PaperVIIAffinePosterior Nightfall.GEv6.CharacterMarginals
open Classical
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

def binarySecretCharacter (s : Secret (ZMod 2) V) : AddChar V ℂ where
  toFun a := sgn (s a)
  map_zero_eq_one' := by simp [sgn]
  map_add_eq_mul' a b := by rw [s.map_add, sgn_add]

theorem binary_secret_character_bijective :
    Function.Bijective (binarySecretCharacter (V := V)) := by
  letI : Finite (Secret (ZMod 2) V) := Finite.of_injective
    (fun (s : Secret (ZMod 2) V) => fun a => s a) (fun s r h => LinearMap.ext fun a => congrFun h a)
  letI : Fintype (Secret (ZMod 2) V) := Fintype.ofFinite _
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro s r h
    ext a
    exact sgn_inj (congrArg (fun χ : AddChar V ℂ => χ a) h)
  · rw [AddChar.card_eq,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) V),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := V),
      Nightfall.GEv6.CharacterClassCount.dual_dimension]

theorem actual_trace_character_iff (t : Tree (ZMod 2) V) (s r : Secret (ZMod 2) V) :
    trace t r = trace t s ↔
      ∃ u : AddChar (V ⧸ pathSpan t s) ℂ,
        post (pathSpan t s) (binarySecretCharacter s) u = binarySecretCharacter r := by
  rw [trace_eq_iff_annihilator]
  constructor
  · intro hr
    apply post_surj
    intro a ha
    have hz := LinearMap.mem_ker.mp (hr ha)
    change r a - s a = 0 at hz
    change sgn (r a) = sgn (s a)
    rw [sub_eq_zero.mp hz]
  · rintro ⟨u, hu⟩ a ha
    apply LinearMap.mem_ker.mpr
    change r a - s a = 0
    apply sub_eq_zero.mpr
    apply sgn_inj
    change binarySecretCharacter r a = binarySecretCharacter s a
    rw [← hu]
    exact post_agree _ _ _ ha

/-- For an even-dimensional flat-spectrum input, at most q parity labels
reveal at most 2^q Fourier coefficients on each leaf. -/
theorem bent_variance_from_paid_rank (L : Submodule (ZMod 2) V)
    (r m : ℕ) (hL : Module.finrank (ZMod 2) L ≤ r) (hm : r+2 ≤ m)
    (f : AddChar V ℂ → ℝ) (hf : ∀ s, f s = 0 ∨ f s = 1) (c : V → ℝ)
    (hfourier : ∀ s, polynomial univ c s = 2 * f s - 1)
    (hB : ∀ v, |c v| ≤ 1 / (2 : ℝ)^m) (s0 : AddChar V ℂ) :
    (15/64 : ℝ) ≤ postVar L f s0 := by
  apply bent_indicator_affine_variance L f hf c hfourier _ hB _ s0
  have hcard : (univ.filter fun v => v ∈ L).card = 2 ^ Module.finrank (ZMod 2) L := by
    rw [← Fintype.card_subtype]
    simpa using (Module.card_eq_pow_finrank (K := ZMod 2) (V := L))
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
  have hpow : (2 : ℕ)^Module.finrank (ZMod 2) L ≤ 2^r := Nat.pow_le_pow_right (by decide) hL
  have hm' : (2 : ℕ)^(r+2) ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
  have hp := (show (2:ℝ)^Module.finrank (ZMod 2) L ≤ 2^r by exact_mod_cast hpow)
  have hq := (show (2:ℝ)^(r+2) ≤ 2^m by exact_mod_cast hm')
  rw [pow_add] at hq
  nlinarith


theorem bent_actual_adaptive_leaf_variance (t : Tree (ZMod 2) V) (r m : ℕ)
    (hr : ∀ s, (trace t s).length ≤ r) (hm : r+2 ≤ m)
    (f : AddChar V ℂ → ℝ) (hf : ∀ s, f s = 0 ∨ f s = 1) (c : V → ℝ)
    (hfourier : ∀ s, polynomial univ c s = 2 * f s - 1)
    (hB : ∀ v, |c v| ≤ 1 / (2 : ℝ)^m) (s : Secret (ZMod 2) V) :
    (15/64 : ℝ) ≤ postVar (pathSpan t s) f (binarySecretCharacter s) :=
  bent_variance_from_paid_rank _ r m ((pathSpan_rank_le_length t s).trans (hr s)) hm
    f hf c hfourier hB (binarySecretCharacter s)

end
end Nightfall.GEv6.OneQuery
