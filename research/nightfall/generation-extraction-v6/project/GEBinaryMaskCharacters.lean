import Mathlib

/-! Binary mask operations and characters, independent of orbit witnesses. -/
namespace Nightfall.GEv6
open Finset

abbrev Mask16 := BitVec 16

def maskXorEquiv (x : Mask16) : Mask16 ≃ Mask16 where
  toFun := fun y => x ^^^ y
  invFun := fun y => x ^^^ y
  left_inv := by
    intro y
    change x ^^^ (x ^^^ y) = y
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  right_inv := by
    intro y
    change x ^^^ (x ^^^ y) = y
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

def maskBit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem maskBit_xor (x y : Bool) : maskBit (x ^^ y) = maskBit x + maskBit y := by
  cases x <;> cases y <;> decide

theorem maskBit_and (x y : Bool) : maskBit (x && y) = maskBit x * maskBit y := by
  cases x <;> cases y <;> decide

theorem maskBit_injective : Function.Injective maskBit := by
  intro x y h
  cases x <;> cases y <;> first | rfl | contradiction | (norm_num [maskBit] at h)

def maskDot (x y : BitVec 16) : ZMod 2 :=
  maskBit (x.getLsbD 0) * maskBit (y.getLsbD 0) +
  maskBit (x.getLsbD 1) * maskBit (y.getLsbD 1) +
  maskBit (x.getLsbD 2) * maskBit (y.getLsbD 2) +
  maskBit (x.getLsbD 3) * maskBit (y.getLsbD 3) +
  maskBit (x.getLsbD 4) * maskBit (y.getLsbD 4) +
  maskBit (x.getLsbD 5) * maskBit (y.getLsbD 5) +
  maskBit (x.getLsbD 6) * maskBit (y.getLsbD 6) +
  maskBit (x.getLsbD 7) * maskBit (y.getLsbD 7) +
  maskBit (x.getLsbD 8) * maskBit (y.getLsbD 8) +
  maskBit (x.getLsbD 9) * maskBit (y.getLsbD 9) +
  maskBit (x.getLsbD 10) * maskBit (y.getLsbD 10) +
  maskBit (x.getLsbD 11) * maskBit (y.getLsbD 11) +
  maskBit (x.getLsbD 12) * maskBit (y.getLsbD 12) +
  maskBit (x.getLsbD 13) * maskBit (y.getLsbD 13) +
  maskBit (x.getLsbD 14) * maskBit (y.getLsbD 14) +
  maskBit (x.getLsbD 15) * maskBit (y.getLsbD 15)

def maskParity (x y : BitVec 16) : Bool :=
  (x.getLsbD 0 && y.getLsbD 0) ^^ (x.getLsbD 1 && y.getLsbD 1) ^^ (x.getLsbD 2 && y.getLsbD 2) ^^ (x.getLsbD 3 && y.getLsbD 3) ^^ (x.getLsbD 4 && y.getLsbD 4) ^^ (x.getLsbD 5 && y.getLsbD 5) ^^ (x.getLsbD 6 && y.getLsbD 6) ^^ (x.getLsbD 7 && y.getLsbD 7) ^^ (x.getLsbD 8 && y.getLsbD 8) ^^ (x.getLsbD 9 && y.getLsbD 9) ^^ (x.getLsbD 10 && y.getLsbD 10) ^^ (x.getLsbD 11 && y.getLsbD 11) ^^ (x.getLsbD 12 && y.getLsbD 12) ^^ (x.getLsbD 13 && y.getLsbD 13) ^^ (x.getLsbD 14 && y.getLsbD 14) ^^ (x.getLsbD 15 && y.getLsbD 15)

def maskWalshSign (x y : BitVec 16) : ℤ := if maskParity x y then -1 else 1

theorem maskDot_eq_parity (x y : BitVec 16) :
    maskBit (maskParity x y) = maskDot x y := by
  simp only [maskParity,maskDot,maskBit_xor,maskBit_and]

theorem maskDot_xor_left (x z y : BitVec 16) :
    maskDot (x ^^^ z) y = maskDot x y + maskDot z y := by
  simp only [maskDot,BitVec.getLsbD_xor,maskBit_xor]
  ring

theorem maskWalshSign_xor (x z y : BitVec 16) :
    maskWalshSign (x ^^^ z) y = maskWalshSign x y * maskWalshSign z y := by
  have h : maskParity (x ^^^ z) y = (maskParity x y ^^ maskParity z y) := by
    apply maskBit_injective
    rw [maskBit_xor,maskDot_eq_parity,maskDot_eq_parity,maskDot_eq_parity,maskDot_xor_left]
  unfold maskWalshSign
  rw [h]
  cases maskParity x y <;> cases maskParity z y <;> decide

@[simp] theorem maskBit_false : maskBit false = 0 := rfl
@[simp] theorem maskBit_true : maskBit true = 1 := rfl

end Nightfall.GEv6
