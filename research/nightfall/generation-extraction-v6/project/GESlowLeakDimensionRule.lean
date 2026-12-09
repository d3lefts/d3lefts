import GESlowLeakDimensionHardTarget
import GESlowLeakLatentApprox

namespace Nightfall.GEv6
open Finset Classical Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A T : Type} [Fintype I] [Fintype A] [Fintype T]
  [DecidableEq I] [DecidableEq A] [Nonempty I]

def dimensionBoolReal (b : Bool) : ℝ := if b then 1 else 0

/-- Lemma D in integer-power form (equivalent to the printed logarithmic
threshold). The uniform latent determines the observed input, and every
Boolean target on that latent must be realizable at degree d. -/
theorem dimension_rule_excludes_observation_depth
    (W : T → I → A) (d k : ℕ) (η τ : ℝ) (hη : 0≤η) (hτ : 0≤τ)
    (hA : 2≤Fintype.card A)
    (hthreshold : (2*Fintype.card I)^(6*(Fintype.card A)^k) < 2^Fintype.card T)
    (hmargin : (Real.sqrt τ+Real.sqrt η)^2 < 1/16)
    (hrealize : ∀ u : T → Bool, ∃ f : (I → A) → ℝ,
      (∀ x,0≤f x ∧ f x≤1) ∧ HasProdDegreeLE f d ∧
      (∑ y,(1/(Fintype.card T:ℝ))*(dimensionBoolReal (u y)-f (W y))^2) ≤ η) :
    ¬ ObservationCostAt (sliceMass W (fun (_ : T) => 1/(Fintype.card T:ℝ))) d τ k := by
  let N := Fintype.card I
  let a := Fintype.card A
  let M := Fintype.card T
  let K := PackedDimensionTree I A k
  have hN : 1≤N := Fintype.card_pos
  have hcount := packed_dimension_tree_card (I := I) (A := A) hN hA k
  have hcount' : (Fintype.card K:ℝ) ≤ (2*(N:ℝ))^(a^k) := by
    exact_mod_cast hcount
  have hth : (2*(N:ℝ))^(6*a^k) < (2:ℝ)^M := by exact_mod_cast hthreshold
  have hhard : (Fintype.card K:ℝ)^12*(2:ℝ)^(10*M) < (2:ℝ)^(12*M) := calc
    _ ≤ ((2*(N:ℝ))^(a^k))^12*(2:ℝ)^(10*M) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcount' _) (by positivity)
    _ = ((2*(N:ℝ))^(6*a^k))^2*(2:ℝ)^(10*M) := by
      rw [← pow_mul,← pow_mul]
      congr 2
      omega
    _ < ((2:ℝ)^M)^2*(2:ℝ)^(10*M) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hth (by positivity) two_ne_zero) (by positivity)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega
  let obs := fun i y => W y i
  obtain ⟨u,hu⟩ := hard_bool_target_of_card_bound
    (fun (t : K) y => packedDimensionEval obs y k t) hhard
  obtain ⟨f,hf,hd,hηf⟩ := hrealize u
  intro hObs
  obtain ⟨r,hr,hRisk⟩ := hObs f hf hd
  let g : T → ℝ := fun y => evalRead (fun i (x : I → A) => x i) (W y) r
  have hg : ∑ y,(1/(M:ℝ))*(f (W y)-g y)^2 ≤ τ := by
    rw [treeLoss_eq_original_mse,Extraction.sum_sliceMass_mul] at hRisk
    exact hRisk
  have hmse := weighted_two_stage_mse (fun (_ : T) => 1/(M:ℝ))
    (fun y => dimensionBoolReal (u y)) (fun y => f (W y)) g η τ
    (fun _ => by positivity) hη hτ hηf hg
  obtain ⟨t,ht⟩ := packed_dimension_round_tree obs (Classical.arbitrary I) r k hr
  have hEvalAux (y : T) (t : ReadTree I A) :
      evalRead obs y t = evalRead (fun i (x : I → A) => x i) (W y) t := by
    induction t with
    | stop => rfl
    | read i next ih => exact ih (W y i)
  have hEval (y : T) : evalRead obs y r = g y := hEvalAux y r
  let B := disagreePositions (fun y => packedDimensionEval obs y k t) u
  have hB : M < 4*B.card := hu t
  have hM : 0 < M := by
    by_contra! h
    have hz : M=0 := by omega
    have hBc : B.card ≤ M := card_le_univ _
    omega
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hround (y : T) (hy : y ∈ B) : (1/4:ℝ) ≤ (dimensionBoolReal (u y)-g y)^2 := by
    have hm := (mem_filter.mp hy).2
    change packedDimensionEval obs y k t ≠ u y at hm
    rw [ht y,hEval y] at hm
    change decide ((1/2:ℝ) ≤ g y) ≠ u y at hm
    by_cases hgy : (1/2:ℝ) ≤ g y
    · have hu0 : u y=false := by
        have ht' : true ≠ u y := by simpa only [hgy, decide_true] using hm
        cases h : u y <;> simp_all
      simp only [dimensionBoolReal,hu0,Bool.false_eq_true,if_false,zero_sub,neg_sq]
      nlinarith [mul_nonneg (sub_nonneg.mpr hgy) (show 0≤g y+1/2 by linarith)]
    · have hu1 : u y=true := by
        have ht' : false ≠ u y := by simpa only [hgy, decide_false] using hm
        cases h : u y <;> simp_all
      simp only [dimensionBoolReal,hu1,if_true]
      nlinarith [mul_nonneg (show 0≤1/2-g y by linarith)
        (show 0≤3/2-g y by linarith)]
  have hlow : (B.card:ℝ)/(4*(M:ℝ)) ≤
      ∑ y,(1/(M:ℝ))*(dimensionBoolReal (u y)-g y)^2 := calc
    _ = ∑ _y ∈ B,(1/(M:ℝ))*(1/4) := by simp; ring
    _ ≤ ∑ y ∈ B,(1/(M:ℝ))*(dimensionBoolReal (u y)-g y)^2 :=
      sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hround y hy) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => by positivity)
  have hB' : (M:ℝ)<4*(B.card:ℝ) := by exact_mod_cast hB
  have h16 : (1/16:ℝ)<(B.card:ℝ)/(4*(M:ℝ)) := (lt_div_iff₀ (by positivity)).2 (by linarith)
  exact (not_lt_of_ge (hlow.trans hmse)) (hmargin.trans h16)

end
end Nightfall.GEv6
