import GEActualCosetLawAdapter
import GEInvariantCoset

namespace Nightfall.GEv6.Mix
open Finset Classical Nightfall.GEv6 Nightfall.GEv6.LocalMove Nightfall.GEv6.OneQuery
open Nightfall.GEv6.ParallelOptimum Nightfall.GEv6.CharacterMarginals
open Nightfall.StructuralInformation.T2UniformParseval
noncomputable section
attribute [local instance] quotFintype
variable {n : ℕ} [Nonempty (Fin n)]

private theorem z2_split_58 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem actual_code_sign (C : Submodule (ZMod 2) (Word n))
    (w : Word n) (c : C) (i : Fin n) :
    coord (WeylRank.ell C) (actualTranslation w) (codeEval C c) i =
      actualTranslation (w + c.val) i := by
  rw [translated_code_coordinate C]
  rcases z2_split_58 (w i) with hw | hw <;>
    rcases z2_split_58 (c.val i) with hc | hc <;>
    simp [actualTranslation,sgn,hw,hc,one_add_one_z2]

def actualStage1 (S : Finset (Fin n)) (y : Word n) : Fin n → Bool :=
  fun i => if i ∈ S then actualBoolWord y i else false

theorem actual_stage1_eq (C : Submodule (ZMod 2) (Word n))
    (S : Finset (Fin n)) (w : Word n) (c : C) :
    Xread (WeylRank.ell C) S (actualTranslation w) (codeEval C c) =
      actualStage1 S (w + c.val) := by
  funext i
  unfold actualStage1 Xread
  have h := congrFun (actual_translated_word C w c) i
  change decide (coord (WeylRank.ell C) (actualTranslation w) (codeEval C c) i = 1) =
    actualBoolWord (w + c.val) i at h
  rw [h]

def actualDecoded (C : Submodule (ZMod 2) (Word n)) (S : Finset (Fin n))
    (y : Word n) (i : Fin n) : Bool :=
  let l := WeylRank.ell C
  decide (actualTranslation y i * actualTranslation y (repOf l S i) *
    ∏ j ∈ decSet l S i, actualTranslation y j = 1)

theorem actual_decoded_eq (C : Submodule (ZMod 2) (Word n))
    (S : Finset (Fin n)) (w : Word n) (c : C)
    (hdec : ∀ i, zr (Zdec (WeylRank.ell C) S (actualTranslation w) i) =
      coord (WeylRank.ell C) (actualTranslation w) (codeEval C c) i *
      coord (WeylRank.ell C) (actualTranslation w) (codeEval C c) (repOf (WeylRank.ell C) S i) *
      ∏ j ∈ decSet (WeylRank.ell C) S i,
        coord (WeylRank.ell C) (actualTranslation w) (codeEval C c) j) :
    actualDecoded C S (w+c.val) = Zdec (WeylRank.ell C) S (actualTranslation w) := by
  funext i
  have h := hdec i
  simp only [actual_code_sign C w c] at h
  unfold actualDecoded
  dsimp only
  rw [← h]
  cases Zdec (WeylRank.ell C) S (actualTranslation w) i <;> norm_num [zr]

def actualAccept (pw : Fin n → ℝ) (Kh : Fin n → Fin n → ℂ) (y : Word n) : ℝ :=
  accept (gram pw Kh) (actualTranslation y)

def actualSourceEstimate (C : Submodule (ZMod 2) (Word n)) (S : Finset (Fin n))
    (pw : Fin n → ℝ) (Kh : Fin n → Fin n → ℂ) (p : Word n → ℝ) (k : ℕ) (y : Word n) : ℝ :=
  let l := WeylRank.ell C
  let x := actualStage1 S y
  blockG (clsOf l S) (gram pw Kh)
    (fun a => zr (pathMaj k (nuX l S p actualTranslation x) (actualDecoded C S y) a) *
      kap l S x a)

def actualSourceReadSet (C : Submodule (ZMod 2) (Word n)) (S : Finset (Fin n))
    (p : Word n → ℝ) (k : ℕ) (y : Word n) : Finset (Fin n) :=
  let l := WeylRank.ell C
  S ∪ (pathCoords k (nuX l S p actualTranslation (actualStage1 S y))
    (actualDecoded C S y)).biUnion (fun a => {a,repOf l S a})

theorem actual_source_estimate_congr (C : Submodule (ZMod 2) (Word n))
    (S : Finset (Fin n)) (pw : Fin n → ℝ) (Kh : Fin n → Fin n → ℂ)
    (p : Word n → ℝ) (k : ℕ) (y y' : Word n)
    (h : ∀ i ∈ actualSourceReadSet C S p k y, y i = y' i) :
    actualSourceEstimate C S pw Kh p k y = actualSourceEstimate C S pw Kh p k y' := by
  let l := WeylRank.ell C
  let K := pathCoords k (nuX l S p actualTranslation (actualStage1 S y))
    (actualDecoded C S y)
  change ∀ i ∈ S ∪ K.biUnion (fun a => {a,repOf l S a}), y i = y' i at h
  have hS (i : Fin n) (hi : i ∈ S) : y i = y' i :=
    h i (Finset.mem_union_left _ hi)
  have hstage : actualStage1 S y = actualStage1 S y' := by
    funext i
    by_cases hi : i ∈ S
    · simp [actualStage1,actualBoolWord,hi,hS i hi]
    · simp [actualStage1,hi]
  have hpath (a : Fin n) (ha : a ∈ K) : actualDecoded C S y a = actualDecoded C S y' a := by
    have hloc (i : Fin n) (hi : i ∈ ({a,repOf l S a} : Finset (Fin n))) : y i = y' i :=
      h i (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,ha,hi⟩))
    have hProd : (∏ j ∈ decSet l S a, actualTranslation y j) =
        ∏ j ∈ decSet l S a, actualTranslation y' j := by
      exact Finset.prod_congr rfl (fun j hj => by
        simp only [actualTranslation,hS j ((decSet_spec l S a).1 hj)])
    change decide (actualTranslation y a * actualTranslation y (repOf l S a) *
      (∏ j ∈ decSet l S a, actualTranslation y j) = 1) =
      decide (actualTranslation y' a * actualTranslation y' (repOf l S a) *
      (∏ j ∈ decSet l S a, actualTranslation y' j) = 1)
    have ha₁ : actualTranslation y a = actualTranslation y' a := by
      simp only [actualTranslation,hloc a (by simp)]
    have ha₂ : actualTranslation y (repOf l S a) = actualTranslation y' (repOf l S a) := by
      simp only [actualTranslation,hloc (repOf l S a) (by simp)]
    simp only [ha₁,ha₂,hProd]
  have hmaj := (pathMaj_congr k _ _ _ hpath).1
  unfold actualSourceEstimate
  dsimp only
  rw [← hstage,hmaj]

theorem invariant_source_simulator_tight_budget (C : Submodule (ZMod 2) (Word n))
    (p : Word n → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x,p x=1)
    (hi : ∀ x (c : C), p (x+c.val)=p x)
    (pw : Fin n → ℝ) (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a,pw a=1)
    (Kh : Fin n → Fin n → ℂ) (hK : IsEffect Kh) (η : ℝ) (hη : 0 < η) :
    ∃ (S : Finset (Fin n)) (k : ℕ),
      (∑ y, p y * (actualAccept pw Kh y - actualSourceEstimate C S pw Kh p k y)^2) ≤ 2*η ∧
      (S.card : ℝ)+2*(k:ℝ) ≤
          min (Module.finrank (ZMod 2) C : ℝ) (Real.log (n:ℝ) / (2*η*Real.log 2)) +
          4 * (entropy (sliceMass (cosetSet C) p) / Real.log 2) / η + 2 := by
  let l := WeylRank.ell C
  obtain ⟨S,_,hRank,hStage,hSim⟩ := actual_code_mix (W := Word n) C pw hpw hpw1 η hη
  let B := Hm (fun z => ∑ x, nuX l S p actualTranslation x z) / Real.log 2
  let k := kOf B η
  obtain ⟨hMSE,hk,_,hDec,_,hCount⟩ :=
    hSim Kh hK p hp hp1 actualTranslation actual_translation_squared
  have hBudget := actual_code_budget_le C S p hp hp1
  have hM : (∑ y, p y * (actualAccept pw Kh y - actualSourceEstimate C S pw Kh p k y)^2) =
      mse l pw Kh p actualTranslation (estimator l S pw Kh p actualTranslation k) := by
    rw [← invariant_uniform_code_average C p hi
      (fun y => (actualAccept pw Kh y - actualSourceEstimate C S pw Kh p k y)^2)]
    unfold mse
    apply Finset.sum_congr rfl
    intro w _
    apply congrArg (fun m : ℝ => p w * m)
    rw [← uniform_code_average C
      (fun s => (gPiece l pw Kh (actualTranslation w) s -
        estimator l S pw Kh p actualTranslation k w s)^2)]
    apply congrArg (fun m : ℝ => m / Fintype.card C)
    apply Finset.sum_congr rfl
    intro c _
    have hG : gPiece l pw Kh (actualTranslation w) (codeEval C c) =
        actualAccept pw Kh (w+c.val) := by
      unfold gPiece actualAccept
      rw [show coord l (actualTranslation w) (codeEval C c) =
        actualTranslation (w+c.val) from funext (actual_code_sign C w c)]
    rw [hG]
    unfold actualSourceEstimate estimator
    dsimp only
    rw [actual_stage1_eq C S w c,actual_decoded_eq C S w c (hDec w (codeEval C c))]
  have hEntropy : entropy (pushV l pw) ≤ Real.log (n:ℝ) := by
    have h := entropy_support_le (pushV l pw) (pushV_nonneg l pw hpw)
      ((pushV_total l pw).trans hpw1)
    let P := Finset.univ.filter (fun a => 0 < pushV l pw a)
    have hP : P ⊆ Finset.univ.image l := by
      intro a ha
      by_contra hv
      have hz : pushV l pw a = 0 := by
        unfold pushV sliceMass
        apply Finset.sum_eq_zero
        intro i _
        have hn : l i ≠ a := fun hh => hv (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hh⟩)
        simp [hn]
      exact (lt_irrefl (0:ℝ)) (hz ▸ (Finset.mem_filter.mp ha).2)
    have hPos : 0 < P.card := by
      by_contra! hc
      have hzero (a : Module.Dual (ZMod 2) C) : pushV l pw a = 0 := by
        apply le_antisymm _ (pushV_nonneg l pw hpw a)
        exact le_of_not_gt (fun ha => (Nat.not_lt_of_ge hc)
          (Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩))
      have ht := (pushV_total l pw).trans hpw1
      simp [hzero] at ht
    have hLe : P.card ≤ n :=
      (Finset.card_le_card hP).trans (Finset.card_image_le.trans_eq (by simp))
    have hPos' : (0:ℝ) < P.card := by exact_mod_cast hPos
    have hLe' : (P.card:ℝ) ≤ (n:ℝ) := by exact_mod_cast hLe
    exact h.trans (Real.log_le_log hPos' hLe')
  have hS : (S.card : ℝ) ≤
      min (Module.finrank (ZMod 2) C : ℝ) (Real.log (n:ℝ) / (2*η*Real.log 2)) :=
    le_min (by exact_mod_cast hRank)
      (hStage.trans (div_le_div_of_nonneg_right hEntropy (by positivity)))
  refine ⟨S,k,hM.le.trans hMSE,?_⟩
  have hk' : 2*(k:ℝ) ≤ 4*B/η + 2 := hk
  have hb : B ≤ entropy (sliceMass (cosetSet C) p) / Real.log 2 := hBudget
  linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)) hη.le]

theorem invariant_source_simulator_tight (C : Submodule (ZMod 2) (Word n))
    (p : Word n → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x,p x=1)
    (hi : ∀ x (c : C), p (x+c.val)=p x)
    (pw : Fin n → ℝ) (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a,pw a=1)
    (Kh : Fin n → Fin n → ℂ) (hK : IsEffect Kh) (η : ℝ) (hη : 0 < η) :
    ∃ (S : Finset (Fin n)) (k : ℕ),
      (∑ y, p y * (actualAccept pw Kh y - actualSourceEstimate C S pw Kh p k y)^2) ≤ 2*η ∧
      ∀ y : Word n,
        ((actualSourceReadSet C S p k y).card : ℝ) ≤
          min (Module.finrank (ZMod 2) C : ℝ) (Real.log (n:ℝ) / (2*η*Real.log 2)) +
          4 * (entropy (sliceMass (cosetSet C) p) / Real.log 2) / η + 2 := by
  obtain ⟨S,k,hR,hB⟩ := invariant_source_simulator_tight_budget C p hp hp1 hi pw hpw hpw1 Kh hK η hη
  refine ⟨S,k,hR,?_⟩
  intro y
  let l := WeylRank.ell C
  let Q := pathCoords k (nuX l S p actualTranslation (actualStage1 S y)) (actualDecoded C S y)
  have hP : ∀ i ∈ Q, ({i,repOf l S i} : Finset (Fin n)).card ≤ 2 := by
    intro i _
    exact (card_insert_le _ _).trans (by simp)
  have hC : (actualSourceReadSet C S p k y).card ≤ S.card+2*k := calc
    _ ≤ S.card + (Q.biUnion fun i => {i,repOf l S i}).card := card_union_le _ _
    _ ≤ S.card + ∑ i ∈ Q, ({i,repOf l S i} : Finset (Fin n)).card :=
      Nat.add_le_add_left (card_biUnion_le) _
    _ ≤ S.card + ∑ _i ∈ Q, 2 := Nat.add_le_add_left (sum_le_sum hP) _
    _ ≤ S.card + 2*k := by
      simp only [sum_const, smul_eq_mul]
      have hQ : Q.card ≤ k := pathCoords_card _ _ _
      omega
  have h' : ((actualSourceReadSet C S p k y).card:ℝ) ≤ S.card + 2*(k:ℝ) := by
    exact_mod_cast hC
  exact h'.trans hB

theorem invariant_source_simulator (C : Submodule (ZMod 2) (Word n))
    (p : Word n → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x,p x=1)
    (hi : ∀ x (c : C), p (x+c.val)=p x)
    (pw : Fin n → ℝ) (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a,pw a=1)
    (Kh : Fin n → Fin n → ℂ) (hK : IsEffect Kh) (η : ℝ) (hη : 0 < η) :
    ∃ (S : Finset (Fin n)) (k : ℕ),
      (∑ y, p y * (actualAccept pw Kh y - actualSourceEstimate C S pw Kh p k y)^2) ≤ 2*η ∧
      ∀ y : Word n,
        ((actualSourceReadSet C S p k y).card : ℝ) ≤
          min (Module.finrank (ZMod 2) C : ℝ) (Real.log (n+1) / (2*η*Real.log 2)) +
          4 * (entropy (sliceMass (cosetSet C) p) / Real.log 2) / η + 2 := by
  obtain ⟨S,k,hE,hRead⟩ := invariant_source_simulator_tight C p hp hp1 hi pw hpw hpw1 Kh hK η hη
  have hnNat : 0 < n := by
    simpa only [Fintype.card_fin] using (Fintype.card_pos : 0 < Fintype.card (Fin n))
  have hn : (0 : ℝ) < n := by exact_mod_cast hnNat
  have hLog : Real.log (n:ℝ) ≤ Real.log (n+1) :=
    Real.log_le_log hn (by linarith)
  have hmin : min (Module.finrank (ZMod 2) C : ℝ) (Real.log (n:ℝ) / (2*η*Real.log 2)) ≤
      min (Module.finrank (ZMod 2) C : ℝ) (Real.log (n+1) / (2*η*Real.log 2)) :=
    min_le_min le_rfl (div_le_div_of_nonneg_right hLog (by positivity))
  exact ⟨S,k,hE,fun y => (hRead y).trans (by linarith)⟩

end
end Nightfall.GEv6.Mix
