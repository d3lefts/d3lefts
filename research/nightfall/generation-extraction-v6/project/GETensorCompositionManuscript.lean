import GETensorCompositionModel

/-! Corollary 9.1: assemble the actual minimum-locality tensor code
from the already implemented all-depth geometry and resource identities.
The coefficient bridge explicitly accounts for the complementary label
convention in pureWord (zero slice) versus tensorCoefficient (row). -/
namespace Nightfall.GEv6.TensorAxis
open Finset Classical Real
open Nightfall.GEv6 Nightfall.GEv6.LocalMove Nightfall.GEv6.Parallel
open Nightfall.GEv6.ParallelOptimum Nightfall.GEv6.Intersecting
open Nightfall.GEv6.IntersectingComposition Nightfall.GEv6.WeylRank
open Nightfall.GEv6.BlockAlgebraDim Nightfall.GEv6.BlockProductSupport
noncomputable section

theorem tensorCode_parallel_index (L : ℕ) :
    P (tensorCode L) (2^L) = 1 := by
  classical
  apply le_antisymm
  · unfold P
    apply Finset.sup_le
    intro blk hb
    have hv := (Finset.mem_filter.mp hb).2
    unfold score
    rw [finrank_parSub]
    by_cases hex : ∃ b, blockCode (tensorCode L) blk b ≠ ⊥
    · obtain ⟨b, hb⟩ := hex
      have hs : (∑ j, Module.finrank (ZMod 2) (blockCode (tensorCode L) blk j)) =
          Module.finrank (ZMod 2) (blockCode (tensorCode L) blk b) := by
        rw [Finset.sum_eq_single b]
        · intro j _ hj
          have hbot : blockCode (tensorCode L) blk j = ⊥ := by
            by_contra hn
            exact hj (blockCode_unique (tensorCode_intersecting L) hn hb)
          rw [hbot, finrank_bot]
        · intro hn
          exact (hn (mem_univ b)).elim
      rw [hs]
      exact blockCode_dim_le_one (tensorCode L) (2^L)
        (tensorCode_distance_lower L) blk hv b
    · have hs : (∑ j, Module.finrank (ZMod 2) (blockCode (tensorCode L) blk j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hbot : blockCode (tensorCode L) blk j = ⊥ := by
          by_contra hn
          exact hex ⟨j,hn⟩
        rw [hbot,finrank_bot]
      rw [hs]
      decide
  · obtain ⟨g,hg,hn,hw⟩ := tensorCode_minimum_witness L
    let blk : Partition (n:=3^L) := fun i => if g i = 0 then some i else none
    have hd : 1 ≤ (2:ℕ)^L := (Nat.succ_le_iff.mpr (pow_pos (by decide : 0 < (2:ℕ)) L))
    have hv : valid (2^L) blk := by
      intro b
      cases b with
      | none =>
        have hs : (univ.filter (fun i => blk i = none)) =
            univ.filter (fun i => g i ≠ 0) := by
          ext i
          by_cases h : g i = 0 <;> simp [blk,h]
        rw [hs]
        exact hw.le
      | some j =>
        have hs : (univ.filter (fun i => blk i = some j)) ⊆ {j} := by
          intro i hi
          have he := (mem_filter.mp hi).2
          by_cases h : g i = 0
          · simpa [blk,h] using he
          · simp [blk,h] at he
        exact (card_le_card hs).trans (by simpa using hd)
    have hp : g ∈ parSub (tensorCode L) blk := by
      apply mem_parSub.mpr
      intro b
      cases b with
      | none =>
        have he : mask blk none g = g := by
          funext i
          by_cases h : g i = 0 <;> simp [mask_apply,blk,h]
        rw [he]
        exact hg
      | some j =>
        have he : mask blk (some j) g = 0 := by
          funext i
          by_cases h : g i = 0 <;> simp [mask_apply,blk,h]
        rw [he]
        exact Submodule.zero_mem _
    have hs : Submodule.span (ZMod 2) {g} ≤ parSub (tensorCode L) blk := by
      apply Submodule.span_le.mpr
      intro v hv
      have he : v = g := Set.mem_singleton_iff.mp hv
      rw [he]
      exact hp
    have hm := Submodule.finrank_mono hs
    rw [finrank_span_singleton hn] at hm
    exact hm.trans (score_le_P (tensorCode L) (2^L) blk hv)

theorem tensorCode_move_span_dimension (L : ℕ) :
    Module.finrank (ZMod 2) (lowSpan (tensorCode L) (2^L)) = 2^L := by
  rw [tensorCode_lowSpan_full,tensorCode_dim]

theorem tensorCode_parallel_cost_bits (L : ℕ) :
    blockCost (2^L) (uniformCode (tensorCode L)) / Real.log 2 = (2:ℝ)^L - 1 := by
  rw [parallel_optimum _ _ (Nat.succ_le_iff.mpr (pow_pos (by decide : 0 < (2:ℕ)) L)),tensorCode_dim,tensorCode_parallel_index]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog] <;> push_cast <;> ring

theorem tensorCode_component_entropy_bits (L : ℕ) :
    (∑ c ∈ (codeSet (tensorCode L)).image (label (tensorCode L) (2^L)),
        Real.negMulLog ((((codeSet (tensorCode L)).filter
          (fun y => label (tensorCode L) (2^L) y = c)).card : ℝ) /
          (codeSet (tensorCode L)).card)) / Real.log 2 = 0 := by
  rw [component_label_entropy_finrank,tensorCode_lowSpan_full]
  simp

theorem tensorCode_generated_algebra_dimension (L : ℕ) :
    Module.finrank ℂ (Nightfall.GEv6.CompressedCenter.genAlg
      (codeSet (tensorCode L)) (2^L)) = (2^((2:ℕ)^L))^2 := by
  rw [code_genAlg_dimension_pow _ _ (Nat.succ_le_iff.mpr (pow_pos (by decide : 0 < (2:ℕ)) L)),tensorCode_lowSpan_full,tensorCode_dim]
  rw [pow_add,pow_two]

/-- The two conventions label the same three nonzero factors, but
zero-slice label 0 corresponds to row 1 and zero-slice label 1 to row 0. -/
theorem complementLabel_involutive : Function.Involutive complementLabel := by
  intro i
  fin_cases i <;> decide

theorem complementSite_involutive (L : ℕ) : Function.Involutive (complementSite L) := by
  induction L with
  | zero => intro r; rfl
  | succ L ih =>
    intro r
    change Fin 3 × Sites L at r
    obtain ⟨i,r⟩ := r
    change (complementLabel (complementLabel i),complementSite L (complementSite L r)) = (i,r)
    rw [complementLabel_involutive i,ih r]

theorem restrict_pureWord_eq_coefficient (L : ℕ) (r : Sites L) :
    restrict L (pureWord L r) = tensorCoefficient L (complementSite L r) := by
  induction L with
  | zero => funext y; rfl
  | succ L ih =>
    change Fin 3 × Sites L at r
    obtain ⟨j,r⟩ := r
    funext y
    change Fin 2 × BasisSites L at y
    obtain ⟨i,y⟩ := y
    have h := congrFun (ih r) y
    change pureWord L r (embed L y) = tensorCoefficient L (complementSite L r) y at h
    change (if (Fin.castLE (by decide) i : Fin 3)=j then 0 else pureWord L r (embed L y)) =
      ternaryFactor (complementLabel j) i * tensorCoefficient L (complementSite L r) y
    rw [h]
    have hf : (if (Fin.castLE (by decide) i : Fin 3)=j then (0:ZMod 2) else 1) =
        ternaryFactor (complementLabel j) i := by
      fin_cases j <;> fin_cases i <;> decide
    rw [← hf]
    split_ifs <;> simp

theorem codeCoefficientEquiv_pure (L : ℕ) (r : Sites L)
    (g : tensorCode L) (hg : (g : Word (3^L)) = reindexWord L (pureWord L r)) :
    codeCoefficientEquiv L g = tensorCoefficient L (complementSite L r) := by
  change restrict L ((reindexWord L).symm g.val) = _
  rw [hg,LinearEquiv.symm_apply_apply,restrict_pureWord_eq_coefficient]

theorem translation_iff_pure_coefficient (L : ℕ) (g : tensorCode L) :
    g ∈ translations (tensorCode L) (2^L) ↔
      codeCoefficientEquiv L g = 0 ∨ PureCoefficient L (codeCoefficientEquiv L g) := by
  constructor
  · intro h
    have hw := (mem_filter.mp h).2
    by_cases hz : g = 0
    · left
      rw [hz,map_zero]
    · right
      have hn : (g : Word (3^L)) ≠ 0 := fun h => hz (Subtype.ext h)
      obtain ⟨r,hr⟩ := (tensorCode_minimum_iff L g.val).mp
        ⟨g.property,hn,le_antisymm hw (tensorCode_distance_lower L _ g.property hn)⟩
      rw [codeCoefficientEquiv_pure L r g hr]
      exact (pure_coefficient_iff_original_row L _).mpr ⟨_,rfl⟩
  · rintro (hz | hp)
    · have h : g = 0 := (codeCoefficientEquiv L).injective (hz.trans (map_zero _).symm)
      rw [h]
      simp [translations,wt]
    · obtain ⟨r,hr⟩ := (pure_coefficient_iff_original_row L _).mp hp
      let s := complementSite L r
      let w : tensorCode L := ⟨reindexWord L (pureWord L s),⟨_,pureWord_parity L s,rfl⟩⟩
      have hw := codeCoefficientEquiv_pure L s w rfl
      rw [show complementSite L s = r from complementSite_involutive L r,hr] at hw
      have he : g = w := (codeCoefficientEquiv L).injective hw.symm
      rw [he]
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change wt (reindexWord L (pureWord L s)) ≤ 2^L
      rw [wt_reindex,pureWord_weight]

theorem translationBall_zero_mem (L t : ℕ) :
    (0 : tensorCode L) ∈ translationBall (tensorCode L) (2^L) t := by
  induction t with
  | zero => simp [translationBall]
  | succ t ih =>
    rw [translationBall,mem_image]
    exact ⟨(0,0),mem_product.mpr ⟨ih,by simp [translations,wt]⟩,by simp⟩

theorem translationBall_iff_tensorRank (L t : ℕ) (g : tensorCode L) :
    g ∈ translationBall (tensorCode L) (2^L) t ↔
      InTensorRankBall L t (codeCoefficientEquiv L g) := by
  induction t generalizing g with
  | zero =>
    constructor
    · intro hg
      have he : g = 0 := by simpa [translationBall] using hg
      rw [he,map_zero]
      exact ⟨[],by simp,by simp,by simp⟩
    · rintro ⟨cs,hk,hp,hs⟩
      cases cs with
      | nil =>
        have he : codeCoefficientEquiv L g = 0 := by simpa using hs.symm
        have hg : g = 0 := (codeCoefficientEquiv L).injective (he.trans (map_zero _).symm)
        simp [hg,translationBall]
      | cons c cs => simp at hk
  | succ t ih =>
    constructor
    · intro hg
      rw [translationBall,mem_image] at hg
      obtain ⟨⟨a,b⟩,hab,he⟩ := hg
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨cs,hk,hp,hs⟩ := (ih a).mp ha
      rcases (translation_iff_pure_coefficient L b).mp hb with hz | hpb
      · refine ⟨cs,by omega,hp,?_⟩
        rw [← he,map_add,hz,add_zero,hs]
      · refine ⟨cs ++ [codeCoefficientEquiv L b],?_,?_,?_⟩
        · simp only [List.length_append,List.length_singleton]
          omega
        · intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact hp c hc
          · have hec : c = codeCoefficientEquiv L b := by simpa using hc
            rw [hec]
            exact hpb
        · rw [List.sum_append,List.sum_singleton,hs,← map_add,he]
    · rintro ⟨cs,hk,hp,hs⟩
      cases cs with
      | nil =>
        have he : codeCoefficientEquiv L g = 0 := by simpa using hs.symm
        have hg : g = 0 := (codeCoefficientEquiv L).injective (he.trans (map_zero _).symm)
        rw [hg]
        exact translationBall_zero_mem L _
      | cons c cs =>
        let a := (codeCoefficientEquiv L).symm cs.sum
        let b := (codeCoefficientEquiv L).symm c
        have ha : a ∈ translationBall (tensorCode L) (2^L) t := (ih a).mpr
          ⟨cs,by simpa using (Nat.le_of_succ_le_succ hk),
            fun x hx => hp x (List.mem_cons_of_mem _ hx),by simp [a]⟩
        have hb : b ∈ translations (tensorCode L) (2^L) :=
          (translation_iff_pure_coefficient L b).mpr (Or.inr (by simpa [b] using hp c (by simp)))
        rw [translationBall,mem_image]
        refine ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
        apply (codeCoefficientEquiv L).injective
        rw [map_add]
        simp only [a,b,LinearEquiv.apply_symm_apply]
        rw [← hs,List.sum_cons,add_comm]

theorem coefficient_rank_ball_card (L t : ℕ) :
    (translationBall (tensorCode L) (2^L) t).card = (coefficientRankBall L t).card := by
  classical
  have h : (translationBall (tensorCode L) (2^L) t).map
      (codeCoefficientEquiv L).toEquiv.toEmbedding = coefficientRankBall L t := by
    ext q
    constructor
    · intro hq
      obtain ⟨g,hg,he⟩ := mem_map.mp hq
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [← he]
      exact (translationBall_iff_tensorRank L t g).mp hg
    · intro hq
      let g := (codeCoefficientEquiv L).symm q
      have hg : InTensorRankBall L t (codeCoefficientEquiv L g) := by
        simpa [g] using (mem_filter.mp hq).2
      exact mem_map.mpr ⟨g,(translationBall_iff_tensorRank L t g).mpr hg,by simp [g]⟩
  rw [← h,card_map]

theorem tensorCode_rank_filtration (L t : ℕ) :
    Module.finrank ℂ ↥((Submodule.span ℂ (compressedPaulis (tensorCode L) (2^L)))^(t+1) :
        Submodule ℂ (Matrix (tensorCode L) (tensorCode L) ℂ)) =
      (coefficientRankBall L (t+1)).card * 2^((2:ℕ)^L) := by
  rw [tensorCode_composition_rank,coefficient_rank_ball_card]

/-- A step budget is a sum of actual admissible codeword differences,
including the permitted zero step. -/
theorem withinMoves_iff_translationBall (L t : ℕ) (x y : tensorCode L) :
    TensorWithinMoves L t x y ↔ y-x ∈ translationBall (tensorCode L) (2^L) t := by
  induction t generalizing y with
  | zero =>
    change (x=y) ↔ y-x ∈ translationBall (tensorCode L) (2^L) 0
    simp [translationBall,sub_eq_zero,eq_comm]
  | succ t ih =>
    constructor
    · rintro ⟨z,hz,hm⟩
      rw [translationBall,mem_image]
      refine ⟨(z-x,y-z),mem_product.mpr ⟨(ih z).mp hz,?_⟩,?_⟩
      · apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        change wt (y.val-z.val) ≤ 2^L
        rw [← diffCount_eq_wt_sub]
        exact hm.2.2
      · rw [add_comm]
        exact sub_add_sub_cancel y z x
    · intro hy
      rw [translationBall,mem_image] at hy
      obtain ⟨⟨a,b⟩,hab,he⟩ := hy
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      let z := x+a
      refine ⟨z,(ih z).mpr ?_,?_⟩
      · have hz : z-x=a := by dsimp [z]; abel
        rwa [hz]
      · have hstep : y-z=b := by
          dsimp [z]
          calc
            y-(x+a) = (y-x)-a := by abel
            _ = b := by rw [← he]; abel
        refine ⟨z.property,y.property,?_⟩
        rw [diffCount_eq_wt_sub]
        change wt ((y-z : tensorCode L) : Word (3^L)) ≤ _
        rw [hstep]
        exact (mem_filter.mp hb).2

theorem withinMoves_iff_tensorRank (L t : ℕ) (x y : tensorCode L) :
    TensorWithinMoves L t x y ↔
      InTensorRankBall L t (codeCoefficientEquiv L y - codeCoefficientEquiv L x) := by
  rw [withinMoves_iff_translationBall,translationBall_iff_tensorRank,map_sub]

theorem tensorCode_observable_gap_bits (L : ℕ) :
    Real.log ((Module.finrank ℂ (Nightfall.GEv6.CompressedCenter.genAlg
      (codeSet (tensorCode L)) (2^L)) : ℝ) /
      (Module.finrank ℂ (Submodule.span ℂ (compressedPaulis (tensorCode L) (2^L))) : ℝ)) /
      Real.log 2 = (2:ℝ)^L - Real.log (1+(3:ℝ)^L)/Real.log 2 := by
  rw [tensorCode_generated_algebra_dimension,tensorCode_direct_rank]
  push_cast
  have hM : 0 < (2:ℝ)^((2:ℕ)^L) := by positivity
  have hn : 0 < 1+(3:ℝ)^L := by positivity
  rw [Real.log_div (pow_ne_zero _ hM.ne') (mul_ne_zero hn.ne' hM.ne'),
      Real.log_mul hn.ne' hM.ne']
  simp only [Real.log_pow]
  push_cast
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog] <;> ring

end
end Nightfall.GEv6.TensorAxis
