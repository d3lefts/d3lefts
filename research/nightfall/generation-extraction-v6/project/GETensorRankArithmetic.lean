import GETensorRankBall

/-! Rank-ball arithmetic and a finite saturation threshold for the all-depth
tensor code. The half-radius sumset argument needs only list concatenation. -/
namespace Nightfall.GEv6.TensorAxis
open Finset

theorem tensor_rank_ball_zero (L k : ℕ) :
    InTensorRankBall L k 0 :=
  ⟨[], by simp, by simp, rfl⟩

theorem tensor_rank_ball_mono {L k t : ℕ} {f : BasisSites L → ZMod 2}
    (h : k ≤ t) (hf : InTensorRankBall L k f) : InTensorRankBall L t f := by
  obtain ⟨cs,hk,hp,he⟩ := hf
  exact ⟨cs,hk.trans h,hp,he⟩

theorem tensor_rank_ball_add {L k t : ℕ} {f g : BasisSites L → ZMod 2}
    (hf : InTensorRankBall L k f) (hg : InTensorRankBall L t g) :
    InTensorRankBall L (k+t) (f+g) := by
  obtain ⟨as,ha,ha',rfl⟩ := hf
  obtain ⟨bs,hb,hb',rfl⟩ := hg
  refine ⟨as ++ bs, by simpa using Nat.add_le_add ha hb, ?_, List.sum_append⟩
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact ha' c h
  · exact hb' c h

theorem tensor_rank_half_radius_clique {L k : ℕ} {f g : BasisSites L → ZMod 2}
    (hf : InTensorRankBall L (k/2) f) (hg : InTensorRankBall L (k/2) g) :
    InTensorRankBall L k (f+g) :=
  tensor_rank_ball_mono (by omega) (tensor_rank_ball_add hf hg)

theorem basis_sites_card (L : ℕ) : Fintype.card (BasisSites L) = 2^L := by
  induction L with
  | zero =>
    change Fintype.card PUnit = 2^0
    simp
  | succ L ih =>
    change Fintype.card (Fin 2 × BasisSites L) = 2^(L+1)
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ, Nat.mul_comm]

theorem tensor_basis_row_is_unit (L : ℕ) (y z : BasisSites L) :
    tensorCoefficient L (embed L y) z = if z = y then 1 else 0 := by
  induction L with
  | zero =>
    have h : z = y := @Subsingleton.elim PUnit inferInstance z y
    exact (if_pos h).symm
  | succ L ih =>
    change Fin 2 × BasisSites L at y z
    obtain ⟨i,y⟩ := y
    obtain ⟨j,z⟩ := z
    have h (a b : Fin 2) :
        ternaryFactor (Fin.castLE (by decide) a) b = if b = a then 1 else 0 := by
      fin_cases a <;> fin_cases b <;> decide
    have hleft : tensorCoefficient (L+1) (embed (L+1) (i,y)) (j,z) =
        ternaryFactor (Fin.castLE (by decide) i) j * tensorCoefficient L (embed L y) z := rfl
    have hpair : ((j,z) : BasisSites (L+1)) = (i,y) ↔ j=i ∧ z=y := by
      change ((j,z) : Fin 2 × BasisSites L) = (i,y) ↔ j=i ∧ z=y
      constructor
      · intro h
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · rintro ⟨hi,hy⟩
        exact Prod.ext hi hy
    rw [hleft,h,ih]
    by_cases hj : j = i
    · by_cases hz : z = y
      · have hp : ((j,z) : BasisSites (L+1)) = (i,y) := hpair.mpr ⟨hj,hz⟩
        rw [if_pos hj, if_pos hz, one_mul]
        exact (if_pos hp).symm
      · have hp : ((j,z) : BasisSites (L+1)) ≠ (i,y) := fun e => hz (hpair.mp e).2
        rw [if_pos hj, if_neg hz, one_mul]
        exact (if_neg hp).symm
    · have hp : ((j,z) : BasisSites (L+1)) ≠ (i,y) := fun e => hj (hpair.mp e).1
      rw [if_neg hj, zero_mul]
      exact (if_neg hp).symm

theorem all_tensor_frequencies_in_rank_ball (L : ℕ) (f : BasisSites L → ZMod 2) :
    InTensorRankBall L (2^L) f := by
  classical
  have hs (s : Finset (BasisSites L)) :
      InTensorRankBall L s.card (∑ y ∈ s, f y • tensorCoefficient L (embed L y)) := by
    induction s using Finset.induction_on with
    | empty => simpa using tensor_rank_ball_zero L 0
    | @insert y s hy ih =>
      rw [Finset.card_insert_of_notMem hy, Finset.sum_insert hy, Nat.add_comm]
      have e : InTensorRankBall L 1 (f y • tensorCoefficient L (embed L y)) := by
        have hb (x : ZMod 2) : x = 0 ∨ x = 1 := by fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
        rcases hb (f y) with h | h
        · rw [h, zero_smul]
          exact tensor_rank_ball_zero L 1
        · rw [h, one_smul]
          exact (tensor_rank_ball_iff_short_row_sum L 1 _).mpr
            ⟨[embed L y], by simp, by simp [rowSum]⟩
      exact tensor_rank_ball_add e ih
  have hf : (∑ y, f y • tensorCoefficient L (embed L y)) = f := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, tensor_basis_row_is_unit]
    rw [Finset.sum_eq_single z]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  have e := hs Finset.univ
  rwa [Finset.card_univ,basis_sites_card,hf] at e

end Nightfall.GEv6.TensorAxis
