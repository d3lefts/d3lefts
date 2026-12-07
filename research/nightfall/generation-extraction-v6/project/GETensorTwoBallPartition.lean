import GETensorRankPairStrata
import GETensorRankArithmetic

namespace Nightfall.GEv6.TensorAxis
open Classical Finset

def RankTwoExact (L : ℕ) (f : BasisSites L → ZMod 2) : Prop :=
  ∃ x y : Sites L, 2 ≤ tensorSiteDistance L x y ∧ pairVector L (x,y) = f

theorem rank_two_exact_nonzero (L : ℕ) (f : BasisSites L → ZMod 2)
    (hf : RankTwoExact L f) : f ≠ 0 := by
  obtain ⟨x,y,hd,rfl⟩ := hf
  have hxy : x≠y := fun h => by
    have hh := (tensor_site_distance_zero L x y).2 h
    omega
  exact tensor_sum_ne_zero L x y hxy

theorem rank_two_exact_nonpure (L : ℕ) (f : BasisSites L → ZMod 2)
    (hf : RankTwoExact L f) (r : Sites L) : tensorCoefficient L r ≠ f := by
  obtain ⟨x,y,hd,rfl⟩ := hf
  have hxy : x≠y := fun h => by
    have hh := (tensor_site_distance_zero L x y).2 h
    omega
  intro he
  have h := (tensor_pair_sum_pure_iff_distance_one L x y hxy).1 ⟨r,he.symm⟩
  omega

theorem rank_ball_two_iff_three_strata (L : ℕ) (f : BasisSites L → ZMod 2) :
    InTensorRankBall L 2 f ↔ f=0 ∨ (∃ x, tensorCoefficient L x = f) ∨ RankTwoExact L f := by
  rw [tensor_rank_ball_iff_short_row_sum]
  constructor
  · rintro ⟨is,hlen,h⟩
    cases is with
    | nil => exact Or.inl (by simpa [rowSum] using h.symm)
    | cons x is =>
      cases is with
      | nil => exact Or.inr (Or.inl ⟨x,by simpa [rowSum] using h⟩)
      | cons y is =>
        cases is with
        | nil =>
          have he : pairVector L (x,y) = f := by simpa [pairVector,rowSum] using h
          by_cases hxy : x=y
          · subst y
            apply Or.inl
            rw [← he]
            funext b
            change tensorCoefficient L x b + tensorCoefficient L x b = 0
            exact (show ∀ z : ZMod 2,z+z=0 by decide) _
          · by_cases hd : tensorSiteDistance L x y = 1
            · obtain ⟨z,hz⟩ := (tensor_pair_sum_pure_iff_distance_one L x y hxy).2 hd
              exact Or.inr (Or.inl ⟨z,hz.symm.trans he⟩)
            · have hzero : tensorSiteDistance L x y ≠ 0 :=
                fun h => hxy ((tensor_site_distance_zero L x y).1 h)
              exact Or.inr (Or.inr ⟨x,y,by omega,he⟩)
        | cons z is => simp at hlen
  · intro h
    rcases h with h|⟨x,hx⟩|⟨x,y,_,he⟩
    · exact ⟨[],by simp,by simpa [rowSum] using h.symm⟩
    · exact ⟨[x],by simp,by simpa [rowSum] using hx⟩
    · exact ⟨[x,y],by simp,by simpa [pairVector,rowSum] using he⟩

theorem ternary_sites_card (L : ℕ) : Fintype.card (Sites L) = 3^L := by
  induction L with
  | zero =>
    change Fintype.card PUnit = 3^0
    simp
  | succ L ih =>
    change Fintype.card (Fin 3 × Sites L) = 3^(L+1)
    rw [Fintype.card_prod,Fintype.card_fin,ih,pow_succ,Nat.mul_comm]

end Nightfall.GEv6.TensorAxis
