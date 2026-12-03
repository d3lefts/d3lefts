import GEBinaryMaskCharacters
import GEOrbitWitnessCore

/-! Concrete Walsh definitions and elementary character identities.
No orbit classification or Walsh table realization is needed here. -/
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
  simp only [maskWalshSign, maskParity_unit, hi, if_true]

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

noncomputable def realMaskWalsh (p : Mask16 → ℝ) (s : Mask16) : ℝ :=
  ∑ x, p x * (maskWalshSign x s : ℝ)

theorem realMaskWalsh_zero (p : Mask16 → ℝ) :
    realMaskWalsh p 0 = ∑ x, p x := by
  unfold realMaskWalsh
  apply Finset.sum_congr rfl
  intro x _
  rw [maskSign_symm x 0, maskSign_zero]
  norm_num

def shadowVanish (k : ℕ) (p : Mask16 → ℝ) : Prop :=
  ∀ s ∈ bvRankBall pureBV k, s ≠ 0 → realMaskWalsh p s = 0

end Nightfall.GEv6
