import GEInvariantSimulatorPaid

namespace Nightfall.GEv6.Mix
open Finset Classical Nightfall.GEv6.CharacterMarginals Nightfall.GEv6 Nightfall.GEv6.LocalMove Nightfall.GEv6.OneQuery
open Nightfall.GEv6.ParallelOptimum
noncomputable section
variable {n : ℕ} [Nonempty (Fin n)]

/-- A single uniform linear code needs only the first-stage reads.
This removes the mixture rule's rounding charge and uses risk η, not 2η. -/
theorem uniform_code_one_query_stage (C : Submodule (ZMod 2) (Word n))
    (w : Fin n → ℝ) (hw : ∀ i,0 ≤ w i) (hw1 : ∑ i,w i=1)
    (K : Fin n → Fin n → ℂ) (hK : IsEffect K)
    (η : ℝ) (hη : 0 < η) :
    ∃ (S : Finset (Fin n)) (est : C → ℝ),
      (S.card:ℝ) ≤ min (Module.finrank (ZMod 2) C : ℝ) (Real.log (n:ℝ)/(2*η*Real.log 2)) ∧
      (∑ y : C,(actualAccept w K y.val-est y)^2)/(Fintype.card C:ℝ) ≤ η ∧
      ∀ y y' : C, (∀ i∈S,y.val i=y'.val i) → est y=est y' := by
  let l := WeylRank.ell C
  obtain ⟨S,_,hrank,hent,hsim⟩ := stage1 l w hw hw1 η hη
  let σ : Fin n → ℝ := fun _ => 1
  have hσ (i : Fin n) : σ i * σ i = 1 := by simp [σ]
  let L := Submodule.span (ZMod 2) (l '' (S : Set (Fin n)))
  let g := gPiece l w K σ
  let est : C → ℝ := fun y => postMean L g (codeEval C y)
  have hE := bayes_mse_le L g η (hsim K hK σ hσ)
  have hzero : actualTranslation (0:Word n) = σ := by
    funext i
    simp [actualTranslation,σ,sgn]
  have hcoord (y : C) (i : Fin n) :
      coord l σ (codeEval C y) i = actualTranslation y.val i := by
    rw [← hzero]
    simpa [l] using actual_code_sign C 0 y i
  have hval (y : C) : g (codeEval C y) = actualAccept w K y.val := by
    unfold g gPiece actualAccept
    rw [show coord l σ (codeEval C y) = actualTranslation y.val from funext (hcoord y)]
  have hEntropy : entropy (pushV l w) ≤ Real.log (n:ℝ) := by
    have h := entropy_support_le (pushV l w) (pushV_nonneg l w hw) ((pushV_total l w).trans hw1)
    let P := Finset.univ.filter (fun a => 0 < pushV l w a)
    have hP : P ⊆ Finset.univ.image l := by
      intro a ha
      by_contra hv
      have hz : pushV l w a = 0 := by
        unfold pushV sliceMass
        apply Finset.sum_eq_zero
        intro i _
        have hn : l i ≠ a := fun hh => hv (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hh⟩)
        simp [hn]
      exact (lt_irrefl (0:ℝ)) (hz ▸ (Finset.mem_filter.mp ha).2)
    have hPos : 0 < P.card := by
      by_contra! hc
      have hzero (a : Module.Dual (ZMod 2) C) : pushV l w a = 0 := by
        apply le_antisymm _ (pushV_nonneg l w hw a)
        exact le_of_not_gt (fun ha => (Nat.not_lt_of_ge hc)
          (Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩))
      have ht := (pushV_total l w).trans hw1
      simp [hzero] at ht
    have hLe : P.card ≤ n := calc
      P.card ≤ (Finset.univ.image l).card := Finset.card_le_card hP
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    have hPos' : (0:ℝ) < P.card := by exact_mod_cast hPos
    have hLe' : (P.card:ℝ) ≤ (n:ℝ) := by exact_mod_cast hLe
    exact h.trans (Real.log_le_log hPos' hLe')
  refine ⟨S,est,le_min ?_ (hent.trans (div_le_div_of_nonneg_right hEntropy (by positivity))),?_,?_⟩
  · have h := hrank.trans ((Submodule.finrank_le _).trans_eq
        (CharacterClassCount.dual_dimension C))
    exact_mod_cast h
  · simp only [est,← hval]
    rw [uniform_code_average C (fun s => (g s-postMean L g s)^2)]
    exact hE
  · intro u v h
    have hall : ∀ i∈S,coord l σ (codeEval C v) i = coord l σ (codeEval C u) i := by
      intro i hi
      rw [hcoord v,hcoord u]
      simp [actualTranslation,h i hi]
    obtain ⟨t,ht⟩ := (piece_posterior l σ hσ S (codeEval C u) (codeEval C v)).2 hall
    change postMean L g (codeEval C u) = postMean L g (codeEval C v)
    rw [← ht]
    exact (postMean_post L g (codeEval C u) t).symm

end
end Nightfall.GEv6.Mix
