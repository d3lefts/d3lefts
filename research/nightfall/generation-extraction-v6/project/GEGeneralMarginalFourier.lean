import GERobustCharacterShadow

/-! A tensor-depth-independent marginal/Fourier equivalence. The tested
frequencies are exactly products of original coordinate characters with a
bounded number of factors. This uses no table of readout distributions. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.StructuralInformation.T2UniformParseval

variable {G I : Type} [AddCommGroup G] [Fintype G]

private def binaryReadoutSign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def characterReadoutBit (s : AddChar G ℂ) (x : G) : Bool :=
  if sign s x = -1 then true else false

theorem character_readout_bit_sign (h₂ : ∀ x : G, x+x=0) (s : AddChar G ℂ) (x : G) :
    binaryReadoutSign (characterReadoutBit s x) = sign s x := by
  have hs : s x * s x = 1 := by rw [← s.map_add_eq_mul, h₂, s.map_zero_eq_one]
  have hz : (s x-1) * (s x+1) = 0 := by
    calc
      _ = s x*s x-1 := by ring
      _ = 0 := by rw [hs, sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · have h' : s x = 1 := sub_eq_zero.mp h
    norm_num [characterReadoutBit, binaryReadoutSign, sign, h']
  · have h' : s x = -1 := by linear_combination h
    simp [characterReadoutBit, binaryReadoutSign, sign, h']

def characterRowProduct (a : I → AddChar G ℂ) : List I → AddChar G ℂ
  | [] => 1
  | i :: is => a i * characterRowProduct a is

noncomputable def characterReadout (a : I → AddChar G ℂ) (is : List I) (x : G) :
    Fin is.length → Bool :=
  fun j => characterReadoutBit (a is[j]) x

private theorem character_readout_cons_eq (a : I → AddChar G ℂ) (i : I) (is : List I)
    (x : G) (w : Fin (i::is).length → Bool) :
    characterReadout a (i::is) x = w ↔
    characterReadoutBit (a i) x = w 0 ∧ characterReadout a is x = fun j => w j.succ := by
  constructor
  · intro h
    refine ⟨congrFun h 0, ?_⟩
    funext j
    exact congrFun h j.succ
  · rintro ⟨h,t⟩
    funext j
    exact Fin.cases h (fun j => congrFun t j) j

theorem character_row_product_sign (h₂ : ∀ x : G, x+x=0)
    (a : I → AddChar G ℂ) (is : List I) (x : G) :
    sign (characterRowProduct a is) x =
      ∏ j : Fin is.length, binaryReadoutSign (characterReadout a is x j) := by
  classical
  induction is with
  | nil => simp [characterRowProduct, sign]
  | cons i is ih =>
    change sign (characterRowProduct a (i::is)) x =
      ∏ j : Fin (is.length + 1), binaryReadoutSign (characterReadout a (i::is) x j)
    rw [Fin.prod_univ_succ]
    change sign (a i * characterRowProduct a is) x =
      binaryReadoutSign (characterReadoutBit (a i) x) *
      ∏ j : Fin is.length, binaryReadoutSign (characterReadout a is x j)
    rw [binary_character_sign_product h₂, character_readout_bit_sign h₂, ih]

noncomputable def characterSignedReadout (a : I → AddChar G ℂ) (p : G → ℝ)
    (u : AddChar G ℂ) (is : List I) (w : Fin is.length → Bool) : ℝ :=
  ∑ x, if characterReadout a is x = w then p x * sign u x else 0

private theorem signed_readout_nil (a : I → AddChar G ℂ) (p : G → ℝ)
    (u : AddChar G ℂ) (w : Fin ([] : List I).length → Bool) :
    characterSignedReadout a p u [] w = walshReal p u := by
  unfold characterSignedReadout walshReal
  apply Finset.sum_congr rfl
  intro x _
  have h : characterReadout a [] x = w := by
    funext j
    exact Fin.elim0 j
  rw [if_pos h]

private theorem signed_readout_one (a : I → AddChar G ℂ) (p : G → ℝ)
    (is : List I) (w : Fin is.length → Bool) :
    characterSignedReadout a p 1 is w = finiteEntropyPush (characterReadout a is) p w := by
  unfold characterSignedReadout finiteEntropyPush
  apply Finset.sum_congr rfl
  intro x _
  simp [sign]

private theorem signed_readout_cons (h₂ : ∀ x : G, x+x=0)
    (a : I → AddChar G ℂ) (p : G → ℝ) (u : AddChar G ℂ) (i : I) (is : List I)
    (w : Fin (i::is).length → Bool) :
    characterSignedReadout a p u (i::is) w =
      (characterSignedReadout a p u is (fun j => w j.succ) +
        binaryReadoutSign (w 0) *
          characterSignedReadout a p (a i*u) is (fun j => w j.succ)) / 2 := by
  classical
  unfold characterSignedReadout
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  simp only [character_readout_cons_eq, binary_character_sign_product h₂]
  rw [← character_readout_bit_sign h₂ (a i) x]
  by_cases ht : characterReadout a is x = fun j => w j.succ
  · cases hb : characterReadoutBit (a i) x <;> cases hw : w 0 <;>
      simp [ht, hb, hw, binaryReadoutSign] <;> ring
  · simp [ht]

theorem character_signed_readout_match (h₂ : ∀ x : G, x+x=0)
    (a : I → AddChar G ℂ) (p q : G → ℝ) (k : ℕ)
    (hm : ∀ is : List I, is.length ≤ k →
      walshReal p (characterRowProduct a is) = walshReal q (characterRowProduct a is))
    (is before : List I) (hbudget : before.length + is.length ≤ k)
    (w : Fin is.length → Bool) :
    characterSignedReadout a p (characterRowProduct a before) is w =
      characterSignedReadout a q (characterRowProduct a before) is w := by
  induction is generalizing before with
  | nil => rw [signed_readout_nil, signed_readout_nil, hm before (by simpa using hbudget)]
  | cons i is ih =>
    rw [signed_readout_cons h₂, signed_readout_cons h₂]
    have hb : before.length + is.length ≤ k := by simp only [List.length_cons] at hbudget; omega
    have hc : (i::before).length + is.length ≤ k := by
      simp only [List.length_cons] at hbudget ⊢
      omega
    have e := ih (i::before) hc (fun j => w j.succ)
    change characterSignedReadout a p (a i * characterRowProduct a before) is (fun j => w j.succ) =
      characterSignedReadout a q (a i * characterRowProduct a before) is (fun j => w j.succ) at e
    rw [ih before hb (fun j => w j.succ), e]

/-- Exact equivalence for laws on the same binary secret group. Testing lists
allows repeats, which cannot make those lists more informative. -/
theorem character_readout_match_iff_moments (h₂ : ∀ x : G, x+x=0)
    (a : I → AddChar G ℂ) (p q : G → ℝ) (k : ℕ) :
    (∀ is : List I, is.length ≤ k →
      finiteEntropyPush (characterReadout a is) p = finiteEntropyPush (characterReadout a is) q) ↔
    (∀ is : List I, is.length ≤ k →
      walshReal p (characterRowProduct a is) = walshReal q (characterRowProduct a is)) := by
  constructor
  · intro hm is hi
    let t := fun w : Fin is.length → Bool => ∏ j, binaryReadoutSign (w j)
    have e (r : G → ℝ) :
        walshReal r (characterRowProduct a is) =
          ∑ w, finiteEntropyPush (characterReadout a is) r w * t w := by
      rw [finite_entropy_push_expectation]
      unfold walshReal
      apply Finset.sum_congr rfl
      intro x _
      change r x * sign (characterRowProduct a is) x =
        r x * (∏ j, binaryReadoutSign (characterReadout a is x j))
      rw [character_row_product_sign h₂]
    rw [e p, e q, hm is hi]
  · intro hm is hi
    funext w
    have e := character_signed_readout_match h₂ a p q k hm is [] (by simpa using hi) w
    simpa only [characterRowProduct, signed_readout_one] using e

end Nightfall.GEv6
