import GEEndpoint91Statements

namespace Nightfall.GEv6.Endpoint91
open Finset Classical Nightfall.GEv6.LocalMove
open Nightfall.GEv6.TensorAxis Nightfall.GEv6.IntersectingComposition
open Nightfall.GEv6.Intersecting Nightfall.GEv6.Parallel Nightfall.GEv6.ParallelOptimum
noncomputable section

/-- Maximal shortened dimension at minimum distance. The maximizing
partition consists of one minimum-word support and singleton leftovers. -/
theorem parallel_optimum_one : parallelClaim := by
  intro L hL
  let C := tensorCode L
  let d : ℕ := 2^L
  have hd : 1 ≤ d := by dsimp [d]; positivity
  obtain ⟨blk,hblk,hmax⟩ := P_attained C d hd
  have hupper : P C d ≤ 1 := by
    rw [← hmax, score, finrank_parSub]
    by_cases hex : ∃ b, blockCode C blk b ≠ ⊥
    · obtain ⟨b,hb⟩ := hex
      rw [Finset.sum_eq_single b]
      · exact blockCode_dim_le_one C d (tensorCode_distance_lower L) blk hblk b
      · intro b' _ hne
        have hz : blockCode C blk b' = ⊥ := by
          by_contra hn
          exact hne (blockCode_unique (tensorCode_intersecting L) hn hb)
        rw [hz,finrank_bot]
      · intro h; exact (h (mem_univ b)).elim
    · push_neg at hex
      simp [hex,finrank_bot]
  obtain ⟨g,hg,hgn,hgw⟩ := tensorCode_minimum_witness L
  let part : Partition (n:=3^L) := fun i => if g i ≠ 0 then none else some i
  have hpart : valid d part := by
    intro b
    cases b with
    | none =>
      have he : univ.filter (fun i => part i = none) =
          univ.filter (fun i => g i ≠ 0) := by
        ext i
        by_cases hi : g i ≠ 0 <;> simp [part,hi]
      rw [he]
      exact hgw.le
    | some j =>
      have hs : univ.filter (fun i => part i = some j) ⊆ {j} := by
        intro i hi
        have h := (mem_filter.mp hi).2
        by_cases hi' : g i ≠ 0 <;> simp [part,hi'] at h
        simpa using h
      exact (card_le_card hs).trans (by simpa using hd)
  have hgpar : g ∈ parSub C part := by
    apply mem_parSub.mpr
    intro b
    cases b with
    | none =>
      have hm : mask part none g = g := by
        funext i
        by_cases hi : g i ≠ 0 <;> simp [mask_apply,part,hi]
      rw [hm]
      exact hg
    | some j =>
      have hm : mask part (some j) g = 0 := by
        funext i
        by_cases hi : g i ≠ 0 <;> simp [mask_apply,part,hi]
      rw [hm]
      exact C.zero_mem
  have hspan : Submodule.span (ZMod 2) {g} ≤ parSub C part := by
    apply Submodule.span_le.mpr
    intro v hv
    have he : v = g := Set.mem_singleton_iff.mp hv
    rwa [he]
  have hr := Submodule.finrank_mono hspan
  rw [finrank_span_singleton hgn] at hr
  exact le_antisymm hupper (hr.trans (score_le_P C d part hpart))

/-- Switching the zero slice index to its coefficient label is a bijection:
zero slice 0 corresponds to (0,1), zero slice 1 to (1,0). -/
def swapRows : (L : ℕ) → Sites L ≃ Sites L
  | 0 => Equiv.refl _
  | L+1 => (Equiv.swap (0 : Fin 3) 1).prodCongr (swapRows L)

theorem restrict_pure_eq_row (L : ℕ) (r : Sites L) :
    restrict L (pureWord L r) = tensorCoefficient L (swapRows L r) := by
  induction L with
  | zero =>
    funext y
    rfl
  | succ L ih =>
    obtain ⟨j,r⟩ := r
    funext y
    obtain ⟨i,z⟩ := y
    change (if Fin.castLE (by decide) i = j then 0 else pureWord L r (embed L z)) =
      ternaryFactor (Equiv.swap (0 : Fin 3) 1 j) i * tensorCoefficient L (swapRows L r) z
    have he := congrFun (ih r) z
    change pureWord L r (embed L z) = _ at he
    rw [he]
    have hf : (if Fin.castLE (by decide) i = j then (0 : ZMod 2) else 1) =
        ternaryFactor (Equiv.swap (0 : Fin 3) 1 j) i := by
      fin_cases i <;> fin_cases j <;> decide
    rw [← hf]
    split_ifs <;> simp

theorem coeff_pure_word (L : ℕ) (r : Sites L) :
    coeff L ⟨reindexWord L (pureWord L r),⟨_,pureWord_parity L r,rfl⟩⟩ =
      tensorCoefficient L (swapRows L r) := by
  change restrict L ((reindexWord L).symm (reindexWord L (pureWord L r))) = _
  rw [LinearEquiv.symm_apply_apply,restrict_pure_eq_row]

theorem translation_coeff_iff (L : ℕ) (g : tensorCode L) :
    g ∈ translations (tensorCode L) (2^L) ↔
      coeff L g = 0 ∨ PureCoefficient L (coeff L g) := by
  constructor
  · intro hg
    by_cases hz : g = 0
    · exact Or.inl (by rw [hz,map_zero])
    · have hn : (g : Word (3^L)) ≠ 0 := fun h => hz (Subtype.ext h)
      have hw := (mem_filter.mp hg).2
      have hmin := le_antisymm hw (tensorCode_distance_lower L _ g.property hn)
      obtain ⟨r,hr⟩ := (tensorCode_minimum_iff L g.val).mp ⟨g.property,hn,hmin⟩
      have he : g = ⟨reindexWord L (pureWord L r),⟨_,pureWord_parity L r,rfl⟩⟩ :=
        Subtype.ext hr
      right
      rw [he,coeff_pure_word]
      exact (pure_coefficient_iff_original_row L _).mpr ⟨swapRows L r,rfl⟩
  · rintro (hz|hp)
    · have he : g = 0 := (coeff L).injective (hz.trans (map_zero (coeff L)).symm)
      rw [he]
      simp [translations,wt]
    · obtain ⟨x,hx⟩ := (pure_coefficient_iff_original_row L _).mp hp
      let r := (swapRows L).symm x
      let u : tensorCode L := ⟨reindexWord L (pureWord L r),⟨_,pureWord_parity L r,rfl⟩⟩
      have he : g = u := (coeff L).injective (by
        rw [show coeff L u = tensorCoefficient L (swapRows L r) from coeff_pure_word L r,
          Equiv.apply_symm_apply]
        exact hx.symm)
      rw [he]
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change wt (reindexWord L (pureWord L r)) ≤ _
      rw [wt_reindex,pureWord_weight]

/-- Every path-budget displacement is a sum of at most t pure tensors,
and every such sum is achieved. Zero moves pad shorter paths. -/
theorem rank_ball_identification : rankBallClaim := by
  intro L t
  induction t with
  | zero =>
    intro g
    constructor
    · intro h
      have hg : g = 0 := by simpa [translationBall] using h
      refine ⟨[],by simp,by simp,?_⟩
      simp [hg]
    · rintro ⟨cs,hc,_,hs⟩
      have hz : cs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hc)
      rw [hz] at hs
      have hg : g = 0 := (coeff L).injective (by simpa using hs.symm)
      simp [translationBall,hg]
  | succ t ih =>
    intro g
    constructor
    · intro hg
      rw [translationBall,mem_image] at hg
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := hg
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨cs,hcs,hpure,hs⟩ := (ih a).mp ha
      rcases (translation_coeff_iff L b).mp hb with hz|hp
      · refine ⟨cs,hcs.trans (Nat.le_succ _),hpure,?_⟩
        rw [map_add,hz,add_zero,hs]
      · refine ⟨coeff L b :: cs,by simp; omega,?_,?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with h|h
          · rwa [h]
          · exact hpure c h
        · rw [List.sum_cons,hs,map_add,add_comm]
    · rintro ⟨cs,hcs,hpure,hs⟩
      cases cs with
      | nil =>
        have hg : g = 0 := (coeff L).injective (by simpa using hs.symm)
        rw [hg,translationBall,mem_image]
        refine ⟨(0,0),mem_product.mpr ⟨?_,?_⟩,by simp⟩
        · exact (ih 0).mpr ⟨[],by simp,by simp,by simp⟩
        · exact (translation_coeff_iff L 0).mpr (Or.inl (map_zero _))
      | cons c cs =>
        let a := (coeff L).symm cs.sum
        let b := (coeff L).symm c
        have ha : a ∈ translationBall (tensorCode L) (2^L) t := by
          apply (ih a).mpr
          refine ⟨cs,by simp at hcs; omega,?_,by simp [a]⟩
          intro v hv
          exact hpure v (by simp [hv])
        have hb : b ∈ translations (tensorCode L) (2^L) := by
          apply (translation_coeff_iff L b).mpr
          right
          simpa [b] using hpure c (by simp)
        rw [translationBall,mem_image]
        refine ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
        apply (coeff L).injective
        rw [map_add]
        simpa [a,b,List.sum_cons,add_comm] using hs

end
end Nightfall.GEv6.Endpoint91
