import GEWalshRealization
import GEWalshCollision

/-! The concrete probability-law collision and entropy bounds for order
four. Directly use the realized integer bit-mask Walsh transform, cast
to reals. This avoids accidentally using BitVec's modular addition
instead of binary XOR. -/
namespace Nightfall.GEv6
open Finset Real

theorem maskSign_symm (x y : Mask16) :
    maskWalshSign x y = maskWalshSign y x := by
  have h : maskDot x y = maskDot y x := by unfold maskDot; ring
  rw [← maskDot_eq_parity,← maskDot_eq_parity] at h
  exact congrArg (fun b => if b then (-1:ℤ) else 1) (maskBit_injective h)

theorem maskSign_zero (x : Mask16) : maskWalshSign 0 x = 1 := by
  simp [maskWalshSign,maskParity]

theorem maskSign_square (x y : Mask16) :
    (maskWalshSign x y)^2 = 1 := by
  unfold maskWalshSign
  split <;> norm_num

theorem maskParity_unit (i : Fin 16) (x : Mask16) :
    maskParity (BitVec.ofNat 16 (2^i.val)) x = x.getLsbD i.val := by
  fin_cases i
  · change maskParity (1#16) x = x.getLsbD 0
    have hb0 : (1#16).getLsbD 0 = true := by decide
    have hb1 : (1#16).getLsbD 1 = false := by decide
    have hb2 : (1#16).getLsbD 2 = false := by decide
    have hb3 : (1#16).getLsbD 3 = false := by decide
    have hb4 : (1#16).getLsbD 4 = false := by decide
    have hb5 : (1#16).getLsbD 5 = false := by decide
    have hb6 : (1#16).getLsbD 6 = false := by decide
    have hb7 : (1#16).getLsbD 7 = false := by decide
    have hb8 : (1#16).getLsbD 8 = false := by decide
    have hb9 : (1#16).getLsbD 9 = false := by decide
    have hb10 : (1#16).getLsbD 10 = false := by decide
    have hb11 : (1#16).getLsbD 11 = false := by decide
    have hb12 : (1#16).getLsbD 12 = false := by decide
    have hb13 : (1#16).getLsbD 13 = false := by decide
    have hb14 : (1#16).getLsbD 14 = false := by decide
    have hb15 : (1#16).getLsbD 15 = false := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]
  · change maskParity (2#16) x = x.getLsbD 1
    have hb0 : (2#16).getLsbD 0 = false := by decide
    have hb1 : (2#16).getLsbD 1 = true := by decide
    have hb2 : (2#16).getLsbD 2 = false := by decide
    have hb3 : (2#16).getLsbD 3 = false := by decide
    have hb4 : (2#16).getLsbD 4 = false := by decide
    have hb5 : (2#16).getLsbD 5 = false := by decide
    have hb6 : (2#16).getLsbD 6 = false := by decide
    have hb7 : (2#16).getLsbD 7 = false := by decide
    have hb8 : (2#16).getLsbD 8 = false := by decide
    have hb9 : (2#16).getLsbD 9 = false := by decide
    have hb10 : (2#16).getLsbD 10 = false := by decide
    have hb11 : (2#16).getLsbD 11 = false := by decide
    have hb12 : (2#16).getLsbD 12 = false := by decide
    have hb13 : (2#16).getLsbD 13 = false := by decide
    have hb14 : (2#16).getLsbD 14 = false := by decide
    have hb15 : (2#16).getLsbD 15 = false := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]
  · change maskParity (4#16) x = x.getLsbD 2
    have hb0 : (4#16).getLsbD 0 = false := by decide
    have hb1 : (4#16).getLsbD 1 = false := by decide
    have hb2 : (4#16).getLsbD 2 = true := by decide
    have hb3 : (4#16).getLsbD 3 = false := by decide
    have hb4 : (4#16).getLsbD 4 = false := by decide
    have hb5 : (4#16).getLsbD 5 = false := by decide
    have hb6 : (4#16).getLsbD 6 = false := by decide
    have hb7 : (4#16).getLsbD 7 = false := by decide
    have hb8 : (4#16).getLsbD 8 = false := by decide
    have hb9 : (4#16).getLsbD 9 = false := by decide
    have hb10 : (4#16).getLsbD 10 = false := by decide
    have hb11 : (4#16).getLsbD 11 = false := by decide
    have hb12 : (4#16).getLsbD 12 = false := by decide
    have hb13 : (4#16).getLsbD 13 = false := by decide
    have hb14 : (4#16).getLsbD 14 = false := by decide
    have hb15 : (4#16).getLsbD 15 = false := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]
  · change maskParity (8#16) x = x.getLsbD 3
    have hb0 : (8#16).getLsbD 0 = false := by decide
    have hb1 : (8#16).getLsbD 1 = false := by decide
    have hb2 : (8#16).getLsbD 2 = false := by decide
    have hb3 : (8#16).getLsbD 3 = true := by decide
    have hb4 : (8#16).getLsbD 4 = false := by decide
    have hb5 : (8#16).getLsbD 5 = false := by decide
    have hb6 : (8#16).getLsbD 6 = false := by decide
    have hb7 : (8#16).getLsbD 7 = false := by decide
    have hb8 : (8#16).getLsbD 8 = false := by decide
    have hb9 : (8#16).getLsbD 9 = false := by decide
    have hb10 : (8#16).getLsbD 10 = false := by decide
    have hb11 : (8#16).getLsbD 11 = false := by decide
    have hb12 : (8#16).getLsbD 12 = false := by decide
    have hb13 : (8#16).getLsbD 13 = false := by decide
    have hb14 : (8#16).getLsbD 14 = false := by decide
    have hb15 : (8#16).getLsbD 15 = false := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]
  · change maskParity (16#16) x = x.getLsbD 4
    have hb0 : (16#16).getLsbD 0 = false := by decide
    have hb1 : (16#16).getLsbD 1 = false := by decide
    have hb2 : (16#16).getLsbD 2 = false := by decide
    have hb3 : (16#16).getLsbD 3 = false := by decide
    have hb4 : (16#16).getLsbD 4 = true := by decide
    have hb5 : (16#16).getLsbD 5 = false := by decide
    have hb6 : (16#16).getLsbD 6 = false := by decide
    have hb7 : (16#16).getLsbD 7 = false := by decide
    have hb8 : (16#16).getLsbD 8 = false := by decide
    have hb9 : (16#16).getLsbD 9 = false := by decide
    have hb10 : (16#16).getLsbD 10 = false := by decide
    have hb11 : (16#16).getLsbD 11 = false := by decide
    have hb12 : (16#16).getLsbD 12 = false := by decide
    have hb13 : (16#16).getLsbD 13 = false := by decide
    have hb14 : (16#16).getLsbD 14 = false := by decide
    have hb15 : (16#16).getLsbD 15 = false := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]
  · change maskParity (32#16) x = x.getLsbD 5
    have hb0 : (32#16).getLsbD 0 = false := by decide
    have hb1 : (32#16).getLsbD 1 = false := by decide
    have hb2 : (32#16).getLsbD 2 = false := by decide
    have hb3 : (32#16).getLsbD 3 = false := by decide
    have hb4 : (32#16).getLsbD 4 = false := by decide
    have hb5 : (32#16).getLsbD 5 = true := by decide
    have hb6 : (32#16).getLsbD 6 = false := by decide
    have hb7 : (32#16).getLsbD 7 = false := by decide
    have hb8 : (32#16).getLsbD 8 = false := by decide
    have hb9 : (32#16).getLsbD 9 = false := by decide
    have hb10 : (32#16).getLsbD 10 = false := by decide
    have hb11 : (32#16).getLsbD 11 = false := by decide
    have hb12 : (32#16).getLsbD 12 = false := by decide
    have hb13 : (32#16).getLsbD 13 = false := by decide
    have hb14 : (32#16).getLsbD 14 = false := by decide
    have hb15 : (32#16).getLsbD 15 = false := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]
  · change maskParity (64#16) x = x.getLsbD 6
    have hb0 : (64#16).getLsbD 0 = false := by decide
    have hb1 : (64#16).getLsbD 1 = false := by decide
    have hb2 : (64#16).getLsbD 2 = false := by decide
    have hb3 : (64#16).getLsbD 3 = false := by decide
    have hb4 : (64#16).getLsbD 4 = false := by decide
    have hb5 : (64#16).getLsbD 5 = false := by decide
    have hb6 : (64#16).getLsbD 6 = true := by decide
    have hb7 : (64#16).getLsbD 7 = false := by decide
    have hb8 : (64#16).getLsbD 8 = false := by decide
    have hb9 : (64#16).getLsbD 9 = false := by decide
    have hb10 : (64#16).getLsbD 10 = false := by decide
    have hb11 : (64#16).getLsbD 11 = false := by decide
    have hb12 : (64#16).getLsbD 12 = false := by decide
    have hb13 : (64#16).getLsbD 13 = false := by decide
    have hb14 : (64#16).getLsbD 14 = false := by decide
    have hb15 : (64#16).getLsbD 15 = false := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]
  · change maskParity (128#16) x = x.getLsbD 7
    have hb0 : (128#16).getLsbD 0 = false := by decide
    have hb1 : (128#16).getLsbD 1 = false := by decide
    have hb2 : (128#16).getLsbD 2 = false := by decide
    have hb3 : (128#16).getLsbD 3 = false := by decide
    have hb4 : (128#16).getLsbD 4 = false := by decide
    have hb5 : (128#16).getLsbD 5 = false := by decide
    have hb6 : (128#16).getLsbD 6 = false := by decide
    have hb7 : (128#16).getLsbD 7 = true := by decide
    have hb8 : (128#16).getLsbD 8 = false := by decide
    have hb9 : (128#16).getLsbD 9 = false := by decide
    have hb10 : (128#16).getLsbD 10 = false := by decide
    have hb11 : (128#16).getLsbD 11 = false := by decide
    have hb12 : (128#16).getLsbD 12 = false := by decide
    have hb13 : (128#16).getLsbD 13 = false := by decide
    have hb14 : (128#16).getLsbD 14 = false := by decide
    have hb15 : (128#16).getLsbD 15 = false := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]
  · change maskParity (256#16) x = x.getLsbD 8
    have hb0 : (256#16).getLsbD 0 = false := by decide
    have hb1 : (256#16).getLsbD 1 = false := by decide
    have hb2 : (256#16).getLsbD 2 = false := by decide
    have hb3 : (256#16).getLsbD 3 = false := by decide
    have hb4 : (256#16).getLsbD 4 = false := by decide
    have hb5 : (256#16).getLsbD 5 = false := by decide
    have hb6 : (256#16).getLsbD 6 = false := by decide
    have hb7 : (256#16).getLsbD 7 = false := by decide
    have hb8 : (256#16).getLsbD 8 = true := by decide
    have hb9 : (256#16).getLsbD 9 = false := by decide
    have hb10 : (256#16).getLsbD 10 = false := by decide
    have hb11 : (256#16).getLsbD 11 = false := by decide
    have hb12 : (256#16).getLsbD 12 = false := by decide
    have hb13 : (256#16).getLsbD 13 = false := by decide
    have hb14 : (256#16).getLsbD 14 = false := by decide
    have hb15 : (256#16).getLsbD 15 = false := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]
  · change maskParity (512#16) x = x.getLsbD 9
    have hb0 : (512#16).getLsbD 0 = false := by decide
    have hb1 : (512#16).getLsbD 1 = false := by decide
    have hb2 : (512#16).getLsbD 2 = false := by decide
    have hb3 : (512#16).getLsbD 3 = false := by decide
    have hb4 : (512#16).getLsbD 4 = false := by decide
    have hb5 : (512#16).getLsbD 5 = false := by decide
    have hb6 : (512#16).getLsbD 6 = false := by decide
    have hb7 : (512#16).getLsbD 7 = false := by decide
    have hb8 : (512#16).getLsbD 8 = false := by decide
    have hb9 : (512#16).getLsbD 9 = true := by decide
    have hb10 : (512#16).getLsbD 10 = false := by decide
    have hb11 : (512#16).getLsbD 11 = false := by decide
    have hb12 : (512#16).getLsbD 12 = false := by decide
    have hb13 : (512#16).getLsbD 13 = false := by decide
    have hb14 : (512#16).getLsbD 14 = false := by decide
    have hb15 : (512#16).getLsbD 15 = false := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]
  · change maskParity (1024#16) x = x.getLsbD 10
    have hb0 : (1024#16).getLsbD 0 = false := by decide
    have hb1 : (1024#16).getLsbD 1 = false := by decide
    have hb2 : (1024#16).getLsbD 2 = false := by decide
    have hb3 : (1024#16).getLsbD 3 = false := by decide
    have hb4 : (1024#16).getLsbD 4 = false := by decide
    have hb5 : (1024#16).getLsbD 5 = false := by decide
    have hb6 : (1024#16).getLsbD 6 = false := by decide
    have hb7 : (1024#16).getLsbD 7 = false := by decide
    have hb8 : (1024#16).getLsbD 8 = false := by decide
    have hb9 : (1024#16).getLsbD 9 = false := by decide
    have hb10 : (1024#16).getLsbD 10 = true := by decide
    have hb11 : (1024#16).getLsbD 11 = false := by decide
    have hb12 : (1024#16).getLsbD 12 = false := by decide
    have hb13 : (1024#16).getLsbD 13 = false := by decide
    have hb14 : (1024#16).getLsbD 14 = false := by decide
    have hb15 : (1024#16).getLsbD 15 = false := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]
  · change maskParity (2048#16) x = x.getLsbD 11
    have hb0 : (2048#16).getLsbD 0 = false := by decide
    have hb1 : (2048#16).getLsbD 1 = false := by decide
    have hb2 : (2048#16).getLsbD 2 = false := by decide
    have hb3 : (2048#16).getLsbD 3 = false := by decide
    have hb4 : (2048#16).getLsbD 4 = false := by decide
    have hb5 : (2048#16).getLsbD 5 = false := by decide
    have hb6 : (2048#16).getLsbD 6 = false := by decide
    have hb7 : (2048#16).getLsbD 7 = false := by decide
    have hb8 : (2048#16).getLsbD 8 = false := by decide
    have hb9 : (2048#16).getLsbD 9 = false := by decide
    have hb10 : (2048#16).getLsbD 10 = false := by decide
    have hb11 : (2048#16).getLsbD 11 = true := by decide
    have hb12 : (2048#16).getLsbD 12 = false := by decide
    have hb13 : (2048#16).getLsbD 13 = false := by decide
    have hb14 : (2048#16).getLsbD 14 = false := by decide
    have hb15 : (2048#16).getLsbD 15 = false := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]
  · change maskParity (4096#16) x = x.getLsbD 12
    have hb0 : (4096#16).getLsbD 0 = false := by decide
    have hb1 : (4096#16).getLsbD 1 = false := by decide
    have hb2 : (4096#16).getLsbD 2 = false := by decide
    have hb3 : (4096#16).getLsbD 3 = false := by decide
    have hb4 : (4096#16).getLsbD 4 = false := by decide
    have hb5 : (4096#16).getLsbD 5 = false := by decide
    have hb6 : (4096#16).getLsbD 6 = false := by decide
    have hb7 : (4096#16).getLsbD 7 = false := by decide
    have hb8 : (4096#16).getLsbD 8 = false := by decide
    have hb9 : (4096#16).getLsbD 9 = false := by decide
    have hb10 : (4096#16).getLsbD 10 = false := by decide
    have hb11 : (4096#16).getLsbD 11 = false := by decide
    have hb12 : (4096#16).getLsbD 12 = true := by decide
    have hb13 : (4096#16).getLsbD 13 = false := by decide
    have hb14 : (4096#16).getLsbD 14 = false := by decide
    have hb15 : (4096#16).getLsbD 15 = false := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]
  · change maskParity (8192#16) x = x.getLsbD 13
    have hb0 : (8192#16).getLsbD 0 = false := by decide
    have hb1 : (8192#16).getLsbD 1 = false := by decide
    have hb2 : (8192#16).getLsbD 2 = false := by decide
    have hb3 : (8192#16).getLsbD 3 = false := by decide
    have hb4 : (8192#16).getLsbD 4 = false := by decide
    have hb5 : (8192#16).getLsbD 5 = false := by decide
    have hb6 : (8192#16).getLsbD 6 = false := by decide
    have hb7 : (8192#16).getLsbD 7 = false := by decide
    have hb8 : (8192#16).getLsbD 8 = false := by decide
    have hb9 : (8192#16).getLsbD 9 = false := by decide
    have hb10 : (8192#16).getLsbD 10 = false := by decide
    have hb11 : (8192#16).getLsbD 11 = false := by decide
    have hb12 : (8192#16).getLsbD 12 = false := by decide
    have hb13 : (8192#16).getLsbD 13 = true := by decide
    have hb14 : (8192#16).getLsbD 14 = false := by decide
    have hb15 : (8192#16).getLsbD 15 = false := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]
  · change maskParity (16384#16) x = x.getLsbD 14
    have hb0 : (16384#16).getLsbD 0 = false := by decide
    have hb1 : (16384#16).getLsbD 1 = false := by decide
    have hb2 : (16384#16).getLsbD 2 = false := by decide
    have hb3 : (16384#16).getLsbD 3 = false := by decide
    have hb4 : (16384#16).getLsbD 4 = false := by decide
    have hb5 : (16384#16).getLsbD 5 = false := by decide
    have hb6 : (16384#16).getLsbD 6 = false := by decide
    have hb7 : (16384#16).getLsbD 7 = false := by decide
    have hb8 : (16384#16).getLsbD 8 = false := by decide
    have hb9 : (16384#16).getLsbD 9 = false := by decide
    have hb10 : (16384#16).getLsbD 10 = false := by decide
    have hb11 : (16384#16).getLsbD 11 = false := by decide
    have hb12 : (16384#16).getLsbD 12 = false := by decide
    have hb13 : (16384#16).getLsbD 13 = false := by decide
    have hb14 : (16384#16).getLsbD 14 = true := by decide
    have hb15 : (16384#16).getLsbD 15 = false := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]
  · change maskParity (32768#16) x = x.getLsbD 15
    have hb0 : (32768#16).getLsbD 0 = false := by decide
    have hb1 : (32768#16).getLsbD 1 = false := by decide
    have hb2 : (32768#16).getLsbD 2 = false := by decide
    have hb3 : (32768#16).getLsbD 3 = false := by decide
    have hb4 : (32768#16).getLsbD 4 = false := by decide
    have hb5 : (32768#16).getLsbD 5 = false := by decide
    have hb6 : (32768#16).getLsbD 6 = false := by decide
    have hb7 : (32768#16).getLsbD 7 = false := by decide
    have hb8 : (32768#16).getLsbD 8 = false := by decide
    have hb9 : (32768#16).getLsbD 9 = false := by decide
    have hb10 : (32768#16).getLsbD 10 = false := by decide
    have hb11 : (32768#16).getLsbD 11 = false := by decide
    have hb12 : (32768#16).getLsbD 12 = false := by decide
    have hb13 : (32768#16).getLsbD 13 = false := by decide
    have hb14 : (32768#16).getLsbD 14 = false := by decide
    have hb15 : (32768#16).getLsbD 15 = true := by decide
    simp [maskParity,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,hb13,hb14,hb15]

theorem mask_nonzero_has_sign_flip (x : Mask16) (hx : x ≠ 0) :
    ∃ a : Mask16, maskWalshSign a x = -1 := by
  classical
  have h : ∃ i : Fin 16, x.getLsbD i.val = true := by
    by_contra! hn
    apply hx
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    have he := hn ⟨i,hi⟩
    cases hb : x.getLsbD i <;> simp_all
  obtain ⟨i,hi⟩ := h
  refine ⟨BitVec.ofNat 16 (2^i.val),?_⟩
  simp [maskWalshSign,maskParity_unit,hi]

theorem mask16_card : Fintype.card Mask16 = 65536 := by
  rw [Fintype.card_congr (BitVec.equivFin (m := 16)).toEquiv,Fintype.card_fin]
  norm_num

theorem maskSign_sum (x : Mask16) (hx : x ≠ 0) :
    (∑ s : Mask16, (maskWalshSign s x : ℝ)) = 0 := by
  obtain ⟨a,ha⟩ := mask_nonzero_has_sign_flip x hx
  have he := Equiv.sum_comp (maskXorEquiv a)
    (fun s => (maskWalshSign s x : ℝ))
  change (∑ s : Mask16, (maskWalshSign (a ^^^ s) x : ℝ)) =
    ∑ s : Mask16, (maskWalshSign s x : ℝ) at he
  simp only [maskWalshSign_xor,Int.cast_mul,ha,Int.cast_neg,Int.cast_one,neg_one_mul,
    Finset.sum_neg_distrib] at he
  linarith

theorem maskSign_orthogonality (x y : Mask16) :
    (∑ s : Mask16, (maskWalshSign x s : ℝ)*(maskWalshSign y s : ℝ)) =
      if x=y then 65536 else 0 := by
  classical
  have he (s : Mask16) :
      (maskWalshSign x s : ℝ)*(maskWalshSign y s : ℝ) =
        (maskWalshSign s (x ^^^ y) : ℝ) := by
    rw [maskSign_symm s,maskWalshSign_xor,Int.cast_mul]
  simp_rw [he]
  by_cases h : x=y
  · subst y
    simp [BitVec.xor_self,maskSign_symm,maskSign_zero,mask16_card]
  · have hn : x ^^^ y ≠ 0 := fun hz => h (BitVec.xor_eq_zero_iff.mp hz)
    rw [if_neg h,maskSign_sum _ hn]

noncomputable def realMaskWalsh (p : Mask16 → ℝ) (s : Mask16) : ℝ :=
  ∑ x, p x * (maskWalshSign x s : ℝ)

theorem real_mask_walsh_int_cast (c : Fin 5) (s : Mask16) :
    realMaskWalsh (fun x => (maskCertificate c x : ℝ)) s =
      (walshCertExpected c.val (orbitIndex s) : ℝ) := by
  have h := congrArg (fun n : ℤ => (n : ℝ)) (all_five_walsh_realized c s)
  simpa [realMaskWalsh,maskWalsh,Int.cast_sum,Int.cast_mul] using h

theorem realMaskWalsh_zero (p : Mask16 → ℝ) :
    realMaskWalsh p 0 = ∑ x, p x := by
  simp [realMaskWalsh,maskSign_symm,maskSign_zero]

theorem realMaskWalsh_pairing (F q : Mask16 → ℝ) :
    (∑ s, realMaskWalsh F s * realMaskWalsh q s) =
      65536 * ∑ x, F x*q x := by
  classical
  calc
    _ = ∑ s : Mask16, ∑ x : Mask16, ∑ y : Mask16,
      (F x*q y)*((maskWalshSign x s : ℝ)*(maskWalshSign y s : ℝ)) := by
      apply Finset.sum_congr rfl
      intro s _
      unfold realMaskWalsh
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ x : Mask16, ∑ y : Mask16, (F x*q y)*
      (∑ s : Mask16, (maskWalshSign x s : ℝ)*(maskWalshSign y s : ℝ)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [maskSign_orthogonality,mul_ite,mul_zero]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single x]
      · simp; ring
      · intro y _ hy
        simp [Ne.symm hy]
      · simp

noncomputable def maskAutocorrelation (p : Mask16 → ℝ) (d : Mask16) : ℝ :=
  ∑ x, p x*p (x ^^^ d)

theorem mask_autocorr_zero (p : Mask16 → ℝ) :
    maskAutocorrelation p 0 = ∑ x, (p x)^2 := by
  simp [maskAutocorrelation,pow_two]

theorem mask_autocorr_nonnegative (p : Mask16 → ℝ) (hp : ∀ x, 0 ≤ p x)
    (d : Mask16) : 0 ≤ maskAutocorrelation p d :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hp (x ^^^ d))

theorem mask_autocorr_walsh (p : Mask16 → ℝ) (s : Mask16) :
    realMaskWalsh (maskAutocorrelation p) s = (realMaskWalsh p s)^2 := by
  classical
  unfold realMaskWalsh maskAutocorrelation
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  have he := Equiv.sum_comp (maskXorEquiv x)
    (fun d => p x*p (x ^^^ d)*(maskWalshSign d s : ℝ))
  rw [← he]
  apply Finset.sum_congr rfl
  intro d _
  change p x*p (x ^^^ (x ^^^ d))*(maskWalshSign (x ^^^ d) s : ℝ) =
    (p x*(maskWalshSign x s : ℝ))*(p d*(maskWalshSign d s : ℝ))
  rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor,maskWalshSign_xor,Int.cast_mul]
  ring

def shadowVanish (k : ℕ) (p : Mask16 → ℝ) : Prop :=
  ∀ s ∈ bvRankBall pureBV k, s ≠ 0 → realMaskWalsh p s = 0

theorem mask_rank_zero_mem (k : ℕ) : (0 : Mask16) ∈ bvRankBall pureBV k := by
  rw [order_four_rank_realization]
  have h : maskRank (0:Mask16) = 0 := by decide
  omega

theorem concrete_mask_collision (p F : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hF : ∀ x, 0 ≤ F x) (hF0 : 0 < F 0)
    (k : ℕ) (hv : shadowVanish k p)
    (hcert : ∀ s, s ∉ bvRankBall pureBV k → realMaskWalsh F s ≤ 0) :
    (∑ x, (p x)^2) ≤ realMaskWalsh F 0/(65536*F 0) := by
  have hlow : 65536*F 0*(∑ x, (p x)^2) ≤
      ∑ s, realMaskWalsh F s * realMaskWalsh (maskAutocorrelation p) s := by
    rw [realMaskWalsh_pairing,← mask_autocorr_zero, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.single_le_sum (fun s _ =>
      mul_nonneg (hF s) (mask_autocorr_nonnegative p hp s)) (mem_univ 0)
  have h0 : realMaskWalsh (maskAutocorrelation p) 0 = 1 := by
    rw [mask_autocorr_walsh,realMaskWalsh_zero,hp1,one_pow]
  have hq (s : Mask16) : 0 ≤ realMaskWalsh (maskAutocorrelation p) s := by
    rw [mask_autocorr_walsh]; exact sq_nonneg _
  have hz (s : Mask16) (hs : s ∈ bvRankBall pureBV k) (hn : s ≠ 0) :
      realMaskWalsh (maskAutocorrelation p) s = 0 := by
    rw [mask_autocorr_walsh,hv s hs hn]; norm_num
  exact collision_cap _ _ _ _ _ (by norm_num) hF0 hlow
    (collision_pairing_bound _ _ _ 0 (mask_rank_zero_mem k) h0 hz hcert hq)

theorem primal3_weight_nonnegative (i : Fin 30) : 0 ≤ walshCertWeight 0 i.val := by
  fin_cases i <;> decide

theorem primal4_weight_nonnegative (i : Fin 30) : 0 ≤ walshCertWeight 1 i.val := by
  fin_cases i <;> decide

theorem primal3_sign_checked (i : Fin 30) :
    3 < orbitRank i.val → walshCertExpected 0 i.val ≤ 0 := by
  fin_cases i <;> decide

theorem primal4_sign_checked (i : Fin 30) :
    4 < orbitRank i.val → walshCertExpected 1 i.val ≤ 0 := by
  fin_cases i <;> decide

/-- Actual locality-three collision bound for every feasible (possibly
nonuniform) hidden law; no linear-shadow assumption. -/
theorem order_four_shadow3_collision (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hv : shadowVanish 3 p) :
    (∑ x, (p x)^2) ≤ 1/512 := by
  let F : Mask16 → ℝ := fun x => (maskCertificate 0 x : ℝ)
  have hF : ∀ x, 0 ≤ F x := by
    intro x
    exact_mod_cast primal3_weight_nonnegative ⟨orbitIndex x,orbit_index_bound x⟩
  have h0 : F 0 = 15552 := by norm_num [F,maskCertificate,walshCertWeight,show orbitIndex (0:Mask16)=0 by decide]
  have hhat : realMaskWalsh F 0 = 1990656 := by
    rw [show realMaskWalsh F 0 = _ from real_mask_walsh_int_cast 0 0]
    norm_num [walshCertExpected,show orbitIndex (0:Mask16)=0 by decide]
  have hs (s : Mask16) (hn : s ∉ bvRankBall pureBV 3) : realMaskWalsh F s ≤ 0 := by
    rw [show realMaskWalsh F s = _ from real_mask_walsh_int_cast 0 s]
    have h := (not_le.mp (fun h => hn ((order_four_rank_realization 3 s).mpr h)))
    exact_mod_cast primal3_sign_checked ⟨orbitIndex s,orbit_index_bound s⟩ h
  have h := concrete_mask_collision p F hp hp1 hF (by rw [h0]; norm_num) 3 hv hs
  rw [h0,hhat] at h
  norm_num at h ⊢
  exact h

/-- Actual locality-four collision bound for arbitrary feasible laws. -/
theorem order_four_shadow4_collision (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hv : shadowVanish 4 p) :
    (∑ x, (p x)^2) ≤ 5/41984 := by
  let F : Mask16 → ℝ := fun x => (maskCertificate 1 x : ℝ)
  have hF : ∀ x, 0 ≤ F x := by
    intro x
    exact_mod_cast primal4_weight_nonnegative ⟨orbitIndex x,orbit_index_bound x⟩
  have h0 : F 0 = 53136 := by norm_num [F,maskCertificate,walshCertWeight,show orbitIndex (0:Mask16)=0 by decide]
  have hhat : realMaskWalsh F 0 = 414720 := by
    rw [show realMaskWalsh F 0 = _ from real_mask_walsh_int_cast 1 0]
    norm_num [walshCertExpected,show orbitIndex (0:Mask16)=0 by decide]
  have hs (s : Mask16) (hn : s ∉ bvRankBall pureBV 4) : realMaskWalsh F s ≤ 0 := by
    rw [show realMaskWalsh F s = _ from real_mask_walsh_int_cast 1 s]
    have h := (not_le.mp (fun h => hn ((order_four_rank_realization 4 s).mpr h)))
    exact_mod_cast primal4_sign_checked ⟨orbitIndex s,orbit_index_bound s⟩ h
  have h := concrete_mask_collision p F hp hp1 hF (by rw [h0]; norm_num) 4 hv hs
  rw [h0,hhat] at h
  norm_num at h ⊢
  exact h

end Nightfall.GEv6
