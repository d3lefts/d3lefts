import GETensorRankImageCount
import GETensorPartitionCard
import GERankBallPairCount

namespace Nightfall.GEv6.TensorAxis
open Classical

abbrev Coefficients (L : ℕ) := BasisSites L → ZMod 2
noncomputable instance rankTwoExactFintype (L : ℕ) :
    Fintype {f : Coefficients L // RankTwoExact L f} := Fintype.ofFinite _
noncomputable instance rankBallTwoFintype (L : ℕ) :
    Fintype {f : Coefficients L // InTensorRankBall L 2 f} := Fintype.ofFinite _

theorem ordered_pairs_by_distance (L : ℕ) :
    Fintype.card (Sites L × Sites L) =
    Fintype.card (PairStratum L (· = 0)) +
    Fintype.card (PairStratum L (· = 1)) +
    Fintype.card (PairStratum L (· = 2)) +
    Fintype.card (PairStratum L (fun z => 3 ≤ z)) := by
  classical
  let d (p : Sites L × Sites L) := tensorSiteDistance L p.1 p.2
  letI : Fintype {p : Sites L × Sites L // 1 ≤ d p} := Fintype.ofFinite _
  letI : Fintype {p : Sites L × Sites L // 2 ≤ d p} := Fintype.ofFinite _
  have h₀ := @card_of_two_strata (Sites L × Sites L) inferInstance
    (fun p => d p = 0) (fun p => 1 ≤ d p)
    (pairStratumFintype L (· = 0)) inferInstance (fun p => by omega) (fun p => by omega)
  have h₁ := @card_of_refined_strata (Sites L × Sites L) inferInstance
    (fun p => 1 ≤ d p) (fun p => d p = 1) (fun p => 2 ≤ d p)
    inferInstance (pairStratumFintype L (· = 1)) inferInstance
    (fun p => by omega) (fun p => by omega) (fun p => by omega) (fun p => by omega)
  have h₂ := @card_of_refined_strata (Sites L × Sites L) inferInstance
    (fun p => 2 ≤ d p) (fun p => d p = 2) (fun p => 3 ≤ d p)
    inferInstance (pairStratumFintype L (· = 2)) (pairStratumFintype L (3 ≤ ·))
    (fun p => by omega) (fun p => by omega) (fun p => by omega) (fun p => by omega)
  change Fintype.card (Sites L × Sites L) =
      Fintype.card (PairStratum L (· = 0)) + Fintype.card {p // 1 ≤ d p} at h₀
  change Fintype.card {p // 1 ≤ d p} =
      Fintype.card (PairStratum L (· = 1)) + Fintype.card {p // 2 ≤ d p} at h₁
  change Fintype.card {p // 2 ≤ d p} =
      Fintype.card (PairStratum L (· = 2)) + Fintype.card (PairStratum L (fun z => 3 ≤ z)) at h₂
  omega

theorem rank_two_card_by_images (L : ℕ) :
    Fintype.card {f : Coefficients L // RankTwoExact L f} =
      Fintype.card (Set.range (stratumVector L (· = 2))) +
      Fintype.card (Set.range (stratumVector L (fun z => 3 ≤ z))) := by
  classical
  refine @card_of_refined_strata (Coefficients L) inferInstance (RankTwoExact L)
    (fun f => f ∈ Set.range (stratumVector L (· = 2)))
    (fun f => f ∈ Set.range (stratumVector L (fun z => 3 ≤ z)))
    (rankTwoExactFintype L) (stratumRangeFintype L (· = 2)) (stratumRangeFintype L (3 ≤ ·)) ?_ ?_ ?_ ?_
  · rintro f ⟨⟨⟨x,y⟩,hd⟩,he⟩
    change tensorSiteDistance L x y = 2 at hd
    exact ⟨x,y,by omega,he⟩
  · rintro f ⟨⟨⟨x,y⟩,hd⟩,he⟩
    change 3 ≤ tensorSiteDistance L x y at hd
    exact ⟨x,y,by omega,he⟩
  · rintro f ⟨x,y,hd,he⟩
    by_cases h : tensorSiteDistance L x y = 2
    · exact Or.inl ⟨⟨(x,y),h⟩,he⟩
    · exact Or.inr ⟨⟨(x,y),show 3 ≤ tensorSiteDistance L x y by omega⟩,he⟩
  · rintro f ⟨⟨⟨x,y⟩,hd⟩,he⟩ ⟨⟨⟨u,v⟩,hn⟩,hf⟩
    change tensorSiteDistance L x y = 2 at hd
    change 3 ≤ tensorSiteDistance L u v at hn
    have h := (nonpure_pair_distance_strata L x y u v (by omega) (by omega) (he.trans hf.symm)).1 hd
    omega

theorem two_ball_card_split (L : ℕ) :
    Fintype.card {f : Coefficients L // InTensorRankBall L 2 f} =
      1 + 3^L + Fintype.card {f : Coefficients L // RankTwoExact L f} := by
  classical
  let zero (f : Coefficients L) := f = 0
  let pure (f : Coefficients L) := f ∈ Set.range (tensorCoefficient L)
  let nz (f : Coefficients L) := f ≠ 0 ∧ InTensorRankBall L 2 f
  letI : Fintype {f // zero f} := Fintype.ofFinite _
  letI : Fintype {f // pure f} := Fintype.ofFinite _
  letI : Fintype {f // nz f} := Fintype.ofFinite _
  have h₁ : Fintype.card {f : Coefficients L // InTensorRankBall L 2 f} =
      Fintype.card {f // zero f} + Fintype.card {f // nz f} :=
    card_of_refined_strata (fun f => InTensorRankBall L 2 f) zero nz
      (fun f h => (rank_ball_two_iff_three_strata L f).2 (Or.inl h))
      (fun _ h => h.2) (fun f h => by
        by_cases hf : f = 0
        · exact Or.inl hf
        · exact Or.inr ⟨hf,h⟩) (fun _ h hh => hh.1 h)
  have h₂ : Fintype.card {f // nz f} =
      Fintype.card {f // pure f} + Fintype.card {f : Coefficients L // RankTwoExact L f} :=
    card_of_refined_strata nz pure (RankTwoExact L)
      (fun f h => ⟨by
        rintro rfl
        obtain ⟨x,hx⟩ := h
        exact tensor_coefficient_ne_zero L x hx,
        (rank_ball_two_iff_three_strata L f).2 (Or.inr (Or.inl h))⟩)
      (fun f h => ⟨rank_two_exact_nonzero L f h,
        (rank_ball_two_iff_three_strata L f).2 (Or.inr (Or.inr h))⟩)
      (fun f h => ((rank_ball_two_iff_three_strata L f).1 h.2).resolve_left h.1)
      (fun f ⟨x,hx⟩ h => rank_two_exact_nonpure L f h x hx)
  let e₀ : {f // zero f} ≃ PUnit :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨0,rfl⟩
      left_inv := by
        rintro ⟨x,h⟩
        change x=0 at h
        subst x
        rfl
      right_inv := by intro x; cases x; rfl }
  have hzero : Fintype.card {f // zero f} = 1 :=
    (Fintype.card_congr e₀).trans (by simp)
  have hpure : Fintype.card {f // pure f} = 3^L :=
    by
      let e : {f // pure f} ≃ Sites L :=
        (Equiv.ofInjective (tensorCoefficient L) (tensor_coefficient_injective L)).symm
      exact (Fintype.card_congr e).trans (ternary_sites_card L)
  omega

/-- Exact cardinalities in the manuscript, using the original binary
tensor coefficients and an unconditional all-depth count. -/
theorem exact_tensor_two_ball (L : ℕ) :
    let n : ℝ := (3:ℕ)^L
    (Fintype.card {f : Coefficients L // RankTwoExact L f} : ℝ) =
      n/2*(n-1-2*(L:ℝ)) - (4*n/3)*(L.choose 2) ∧
    (Fintype.card {f : Coefficients L // InTensorRankBall L 2 f} : ℝ) =
      1+n+(n/2*(n-1-2*(L:ℝ)) - (4*n/3)*(L.choose 2)) := by
  dsimp only
  have hp := ordered_pairs_by_distance L
  rw [Fintype.card_prod,ternary_sites_card,pair_shell_count L 0,
    pair_shell_count L 1,pair_shell_count L 2] at hp
  simp only [pow_zero,Nat.choose_zero_right,Nat.mul_one,pow_one,Nat.choose_one_right] at hp
  have ha := distance_two_image_count L
  rw [pair_shell_count L 2] at ha
  have hb := far_image_count L
  have hr := rank_two_card_by_images L
  have hball := two_ball_card_split L
  have hp' := congrArg (fun v : ℕ => (v:ℝ)) hp
  have ha' := congrArg (fun v : ℕ => (v:ℝ)) ha
  have hb' := congrArg (fun v : ℕ => (v:ℝ)) hb
  have hr' := congrArg (fun v : ℕ => (v:ℝ)) hr
  have hball' := congrArg (fun v : ℕ => (v:ℝ)) hball
  push_cast at hp' ha' hb' hr' hball'
  constructor <;> nlinarith only [hp',ha',hb',hr',hball']

end Nightfall.GEv6.TensorAxis
