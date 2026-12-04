import GETensorMinSpan
import GEIntersectingComposition

/-! Coordinate bridge for Corollary 9.1. No independent abstract
distance hypothesis: transfer the exact recursive evaluation model
to the Fin (3^L)-indexed binary code used by the Weyl filtration. -/
namespace Nightfall.GEv6.TensorAxis
open Finset Classical
open Nightfall.GEv6.LocalMove
open Nightfall.GEv6.WeylRank
open Nightfall.GEv6.Intersecting
open Nightfall.GEv6.IntersectingComposition
noncomputable section

def siteIndex (L : ℕ) : Sites L ≃ Fin (3^L) :=
  Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,sites_card])

def reindexWord (L : ℕ) : (Sites L → ZMod 2) ≃ₗ[ZMod 2] Word (3^L) where
  toFun w i := w ((siteIndex L).symm i)
  invFun w i := w (siteIndex L i)
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp
  map_add' a b := rfl
  map_smul' a b := rfl

theorem axisWeight_sum (L : ℕ) (w : Sites L → ZMod 2) :
    axisWeight L w = ∑ x : Sites L, if w x=0 then (0:ℕ) else 1 := by
  induction L with
  | zero =>
    change axisWeight 0 w = ∑ x : PUnit, if w x=0 then (0:ℕ) else 1
    simp [axisWeight]
  | succ L ih =>
    change axisWeight L (fun x => w (0,x)) +
      axisWeight L (fun x => w (1,x)) +
      axisWeight L (fun x => w (2,x)) =
      ∑ z : Fin 3 × Sites L, if w z=0 then (0:ℕ) else 1
    rw [ih,ih,ih,Fintype.sum_prod_type,Fin.sum_univ_three]

theorem wt_reindex (L : ℕ) (w : Sites L → ZMod 2) :
    wt (reindexWord L w)=axisWeight L w := by
  rw [axisWeight_sum]
  unfold wt
  trans ∑ i : Fin (3^L), if reindexWord L w i ≠ 0 then (1:ℕ) else 0
  · simp [Finset.sum_ite]
  have h := Equiv.sum_comp (siteIndex L).symm
    (fun x : Sites L => if w x=0 then (0:ℕ) else 1)
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  change (if w ((siteIndex L).symm i) ≠ 0 then (1:ℕ) else 0) =
    if w ((siteIndex L).symm i)=0 then 0 else 1
  split_ifs <;> simp_all

def tensorCode (L : ℕ) : Submodule (ZMod 2) (Word (3^L)) :=
  (axisCode L).map (reindexWord L).toLinearMap

def axisToTensor (L : ℕ) : axisCode L ≃ₗ[ZMod 2] tensorCode L where
  toFun w := ⟨reindexWord L w.val,⟨w.val,w.property,rfl⟩⟩
  invFun w := ⟨(reindexWord L).symm w.val,by
    obtain ⟨v,hv,he⟩ := w.property
    change reindexWord L v=w.val at he
    rw [← he,LinearEquiv.symm_apply_apply]
    exact hv⟩
  left_inv w := by apply Subtype.ext; exact (reindexWord L).symm_apply_apply w.val
  right_inv w := by apply Subtype.ext; exact (reindexWord L).apply_symm_apply w.val
  map_add' a b := by apply Subtype.ext; exact map_add (reindexWord L) a.val b.val
  map_smul' c a := by apply Subtype.ext; exact map_smul (reindexWord L) c a.val

def restrictLinear (L : ℕ) : axisCode L →ₗ[ZMod 2] (BasisSites L → ZMod 2) where
  toFun w := restrict L w.val
  map_add' a b := rfl
  map_smul' c a := rfl

theorem restrictLinear_bijective (L : ℕ) : Function.Bijective (restrictLinear L) := by
  constructor
  · intro a b h
    apply Subtype.ext
    have ha : AxisParity L a.val := a.property
    have hb : AxisParity L b.val := b.property
    change restrict L a.val = restrict L b.val at h
    rw [← evaluate_restrict L a.val ha,← evaluate_restrict L b.val hb,h]
  · intro q
    exact ⟨⟨evaluate L q,evaluate_axis_parity L q⟩,restrict_evaluate L q⟩

theorem tensorCode_dim (L : ℕ) :
    Module.finrank (ZMod 2) (tensorCode L)=2^L := by
  rw [← (axisToTensor L).finrank_eq,
    (LinearEquiv.ofBijective (restrictLinear L) (restrictLinear_bijective L)).finrank_eq]
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [← Nat.card_eq_fintype_card,basisSites_card]
  norm_num

theorem tensorCode_card (L : ℕ) :
    Fintype.card (tensorCode L)=2^((2:ℕ)^L) := by
  rw [Module.card_eq_pow_finrank (K:=ZMod 2) (V:=tensorCode L),ZMod.card,tensorCode_dim]

theorem tensorCode_intersecting (L : ℕ) : IsIntersecting (tensorCode L) := by
  intro g hg h hh hgn hhn
  let a := (reindexWord L).symm g
  let b := (reindexWord L).symm h
  have ha : AxisParity L a := ((axisToTensor L).symm ⟨g,hg⟩).property
  have hb : AxisParity L b := ((axisToTensor L).symm ⟨h,hh⟩).property
  have hga : a≠0 := by
    intro he
    apply hgn
    rw [← (reindexWord L).apply_symm_apply g]
    change reindexWord L a=0
    rw [he,map_zero]
  have hhb : b≠0 := by
    intro he
    apply hhn
    rw [← (reindexWord L).apply_symm_apply h]
    change reindexWord L b=0
    rw [he,map_zero]
  obtain ⟨i,hi,hj⟩ := axis_intersecting L a b ha hb hga hhb
  refine ⟨siteIndex L i,?_,?_⟩
  · exact hi
  · exact hj

theorem tensorCode_distance_lower (L : ℕ) (g : Word (3^L))
    (hg : g∈tensorCode L) (hn : g≠0) : 2^L≤wt g := by
  obtain ⟨v,hv,he⟩ := hg
  change reindexWord L v=g at he
  rw [← he,wt_reindex]
  apply axis_distance_lower L v hv
  intro hz
  apply hn
  rw [← he,hz,map_zero]

theorem tensorCode_minimum_witness (L : ℕ) :
    ∃ g∈tensorCode L, g≠0 ∧ wt g=2^L := by
  obtain ⟨r⟩ : Nonempty (Sites L) := by
    exact ⟨(siteIndex L).symm ⟨0, by positivity⟩⟩
  refine ⟨reindexWord L (pureWord L r),⟨_,pureWord_parity L r,rfl⟩,?_,?_⟩
  · intro h
    apply pureWord_nonzero L r
    exact (reindexWord L).injective (h.trans (map_zero (reindexWord L)).symm)
  · rw [wt_reindex,pureWord_weight]

theorem tensorCode_minimum_iff (L : ℕ) (g : Word (3^L)) :
    (g∈tensorCode L ∧ g≠0 ∧ wt g=2^L) ↔
      ∃ r : Sites L, g=reindexWord L (pureWord L r) := by
  constructor
  · rintro ⟨hg,hn,hw⟩
    obtain ⟨v,hv,he⟩ := hg
    change reindexWord L v=g at he
    have hvn : v≠0 := by intro hz; apply hn; rw [← he,hz,map_zero]
    have hmin : axisWeight L v=2^L := by rw [← wt_reindex,he,hw]
    obtain ⟨r,hr⟩ := minimum_word_pure L v hv hvn hmin
    exact ⟨r,by rw [← hr,he]⟩
  · rintro ⟨r,rfl⟩
    refine ⟨⟨_,pureWord_parity L r,rfl⟩,?_,by rw [wt_reindex,pureWord_weight]⟩
    intro h
    apply pureWord_nonzero L r
    exact (reindexWord L).injective (h.trans (map_zero (reindexWord L)).symm)

theorem tensorCode_minimum_count (L : ℕ) :
    Nat.card {g : Word (3^L) // g∈tensorCode L ∧ g≠0 ∧ wt g=2^L}=3^L := by
  let e : Sites L ≃ {g : Word (3^L) // g∈tensorCode L ∧ g≠0 ∧ wt g=2^L} :=
    Equiv.ofBijective
      (fun r => ⟨reindexWord L (pureWord L r),
        (tensorCode_minimum_iff L _).mpr ⟨r,rfl⟩⟩)
      ⟨fun a b h => pureWord_injective L ((reindexWord L).injective (congrArg Subtype.val h)),by
        intro g
        obtain ⟨r,hr⟩ := (tensorCode_minimum_iff L g.val).mp g.property
        exact ⟨r,Subtype.ext hr.symm⟩⟩
  exact (Nat.card_congr e.symm).trans (sites_card L)

/-- At the minimum locality the span of all allowed translations is
the entire actual code. -/
theorem tensorCode_lowSpan_full (L : ℕ) :
    lowSpan (tensorCode L) (2^L)=tensorCode L := by
  apply le_antisymm (lowSpan_le _ _)
  conv_lhs => unfold tensorCode; rw [← axisCode_span_pure L,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨v,⟨r,rfl⟩,rfl⟩
  apply Submodule.subset_span
  have h := (tensorCode_minimum_iff L (reindexWord L (pureWord L r))).mpr ⟨r,rfl⟩
  exact ⟨h.1,h.2.2.le⟩

theorem tensorCode_translation_count (L : ℕ) :
    (translations (tensorCode L) (2^L)).card=1+3^L := by
  classical
  let C := tensorCode L
  let d := 2^L
  let S := translations C d
  have h0 : (0:C)∈S := by simp [S,translations,wt]
  let T := S.erase 0
  have hT : T.card=3^L := by
    let e : T ≃ {g : Word (3^L) // g∈tensorCode L ∧ g≠0 ∧ wt g=2^L} := {
      toFun g := by
        have hn : g.val≠0 := (mem_erase.mp g.property).1
        have hw : wt g.val.val≤d := (mem_filter.mp (mem_erase.mp g.property).2).2
        have hnv : g.val.val≠0 := fun h => hn (Subtype.ext h)
        exact ⟨g.val.val,g.val.property,hnv,le_antisymm hw (tensorCode_distance_lower L _ g.val.property hnv)⟩
      invFun g := ⟨⟨g.val,g.property.1⟩,mem_erase.mpr
        ⟨fun h => g.property.2.1 (congrArg Subtype.val h),mem_filter.mpr ⟨mem_univ _,g.property.2.2.le⟩⟩⟩
      left_inv g := by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv g := by apply Subtype.ext; rfl }
    rw [← Fintype.card_coe T,← Nat.card_eq_fintype_card,Nat.card_congr e,tensorCode_minimum_count]
  have hcard := Finset.card_erase_add_one h0
  change T.card+1=S.card at hcard
  change S.card=_
  omega

theorem tensorCode_composition_rank (L t : ℕ) :
    Module.finrank ℂ ↥((Submodule.span ℂ
      (compressedPaulis (tensorCode L) (2^L)))^(t+1) :
        Submodule ℂ (Matrix (tensorCode L) (tensorCode L) ℂ)) =
      (translationBall (tensorCode L) (2^L) (t+1)).card *
        2^((2:ℕ)^L) := by
  obtain ⟨g,hg,hn,hw⟩ := tensorCode_minimum_witness L
  rw [composition_rank _ _ (tensorCode_intersecting L) ⟨g,hg,hn,hw.le⟩ t]
  have hd : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (tensorCode L)) =
      Module.finrank (ZMod 2) (tensorCode L) := by simp
  rw [Module.card_eq_pow_finrank (K:=ZMod 2) (V:=Module.Dual (ZMod 2) (tensorCode L)),
    ZMod.card,hd,tensorCode_dim]

theorem tensorCode_direct_rank (L : ℕ) :
    Module.finrank ℂ (Submodule.span ℂ (compressedPaulis (tensorCode L) (2^L))) =
      (1+3^L)*2^((2:ℕ)^L) := by
  obtain ⟨g,hg,hn,hw⟩ := tensorCode_minimum_witness L
  rw [finrank_compressedPaulis_intersecting (tensorCode_intersecting L) ⟨g,hg,hn,hw.le⟩]
  change (translations (tensorCode L) (2^L)).card *
    Fintype.card (Module.Dual (ZMod 2) (tensorCode L)) = _
  have hd : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (tensorCode L)) =
      Module.finrank (ZMod 2) (tensorCode L) := by simp
  rw [tensorCode_translation_count,Module.card_eq_pow_finrank (K:=ZMod 2)
    (V:=Module.Dual (ZMod 2) (tensorCode L)),ZMod.card,hd,tensorCode_dim]

end
end Nightfall.GEv6.TensorAxis
