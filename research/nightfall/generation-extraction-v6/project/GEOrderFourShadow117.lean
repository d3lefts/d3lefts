import GEShadowOptima
import GEOrderFourShadow117Clauses
import GEOrderFourShadowManuscript

namespace Nightfall.GEv6
open Finset

theorem manuscript_shadow3_sub_ten_not_uniform_affine (p : Mask16 → ℝ)
    (hv : shadowVanish 3 p) (hlt : entropy p / Real.log 2 < 10) :
    ¬ ∃ (D : Finset Mask16) (a : Mask16), XorSpace D ∧ p = uniformAffineMask D a :=
  shadow3_not_uniform_affine_of_card_bound shadow3_card_le_64 p hv hlt

theorem manuscript_shadow3_avoiding_dimension (H : Finset Mask16)
    (hH : XorSpace H) (ha : avoidsRankBall 3 H)
    (d : ℕ) (hd : H.card = 2^d) : d ≤ 6 := by
  have hc := shadow3_card_le_64 H hH ha
  by_contra! hb
  have hle : 128 ≤ (2:ℕ)^d := by
    calc
      128 = (2:ℕ)^7 := by decide
      _ ≤ _ := by gcongr <;> omega
  omega

theorem manuscript_shadow3_dimension_six_witness :
    ∃ H : Finset Mask16, XorSpace H ∧ avoidsRankBall 3 H ∧ H.card = 2^6 :=
  locality3_avoiding_space_optimum.1

end Nightfall.GEv6
