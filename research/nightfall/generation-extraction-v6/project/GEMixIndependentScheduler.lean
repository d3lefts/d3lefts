import GEMixUniformReads
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery Nightfall.StructuralInformation.T2UniformParseval
open Classical
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {ι W : Type} [Fintype ι] [DecidableEq ι]

open scoped BigOperators

theorem stage1_with_independent_labels (ℓ : ι → V) (pw : ι → ℝ) (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a, pw a = 1)
    (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset ι, (∀ j ∈ S, 0 < pw j) ∧
      LinearIndepOn (ZMod 2) ℓ (S : Set ι) ∧
      S.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ℓ)) ∧
      (S.card : ℝ) ≤ entropy (pushV ℓ pw) / (2 * η * Real.log 2) ∧
      ∀ Kh : ι → ι → ℂ, IsEffect Kh → ∀ σ : ι → ℝ, (∀ a, σ a * σ a = 1) →
        ∀ s0 : AddChar V ℂ,
          postVar (Submodule.span (ZMod 2) (ℓ '' (S : Set ι))) (gPiece ℓ pw Kh σ) s0 ≤ η := by
  haveI : Module.Finite (ZMod 2) V := module_finite
  haveI : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hpw1
  have hw : ∀ v, 0 ≤ pushV ℓ pw v := pushV_nonneg ℓ pw hpw
  have hw1 : ∑ v, pushV ℓ pw v = 1 := by rw [pushV_total, hpw1]
  obtain ⟨SV, hInv, hstop⟩ := read_rule_exists (pushV ℓ pw) hw η hη
  have hsupp := hInv.supp
  have hrank : SV.card ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) {v : V | 0 < pushV ℓ pw v}) := by
    apply le_trans hInv.rank (Submodule.finrank_mono (Submodule.span_mono ?_))
    intro a ha
    exact hsupp a ha
  have hent : (SV.card : ℝ) ≤ entropy (pushV ℓ pw) / (2 * η * Real.log 2) := by
    letI := quotFintype (Submodule.span (ZMod 2) (SV : Set V))
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hH : 0 ≤ entropy (push (Submodule.span (ZMod 2) (SV : Set V)) (pushV ℓ pw)) :=
      entropy_law_nonnegative _ (OneQuery.push_nonneg _ _ hw)
        ((OneQuery.push_total (Submodule.span (ZMod 2) (SV : Set V)) (pushV ℓ pw)).trans hw1)
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = 2 * η * Real.log 2 * (SV.card : ℝ) := by ring
      _ ≤ _ := hInv.budget.trans (sub_le_self _ hH)
  have hLI : LinearIndependent (ZMod 2) (fun v : SV => (v : V)) := by
    apply linearIndependent_iff_card_le_finrank_span.mpr
    have heq : Set.range (fun v : SV => (v : V)) = (SV : Set V) := by
      ext v
      constructor
      · rintro ⟨a, rfl⟩
        exact a.property
      · intro hv
        exact ⟨⟨v, hv⟩, rfl⟩
    rw [heq, Fintype.card_coe]
    exact hInv.rank
  -- a representative original coordinate of positive weight for each selected label
  have hrep : ∀ v ∈ SV, ∃ a, ℓ a = v ∧ 0 < pw a := by
    intro v hv
    have hpos := hsupp v hv
    unfold pushV sliceMass at hpos
    have h' : ∑ _a : ι, (0 : ℝ) < ∑ a, (if ℓ a = v then pw a else 0) := by
      rw [Finset.sum_const_zero]
      exact hpos
    obtain ⟨a, -, ha⟩ := Finset.exists_lt_of_sum_lt h'
    by_cases hav : ℓ a = v
    · rw [if_pos hav] at ha
      exact ⟨a, hav, ha⟩
    · rw [if_neg hav] at ha
      exact absurd ha (lt_irrefl 0)
  let rep : V → ι := fun v => if h : ∃ a, ℓ a = v ∧ 0 < pw a then Classical.choose h else
    Classical.arbitrary ι
  have hrep_spec : ∀ v ∈ SV, ℓ (rep v) = v ∧ 0 < pw (rep v) := by
    intro v hv
    have h := hrep v hv
    simp only [rep, dif_pos h]
    exact Classical.choose_spec h
  refine ⟨SV.image rep, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    exact (hrep_spec v hv).2
  · let f : ↥(SV.image rep) → ↥SV := fun j =>
      ⟨ℓ j, by
        obtain ⟨v, hv, he⟩ := Finset.mem_image.mp j.property
        simpa [← he, (hrep_spec v hv).1] using hv⟩
    have hf : Function.Injective f := by
      intro a b hab
      obtain ⟨u, hu, ha⟩ := Finset.mem_image.mp a.property
      obtain ⟨v, hv, hb⟩ := Finset.mem_image.mp b.property
      have huv : u = v := by
        simpa [f, ← ha, ← hb, (hrep_spec u hu).1, (hrep_spec v hv).1] using
          congrArg (fun t : SV => (t : V)) hab
      apply Subtype.ext
      rw [huv] at ha
      exact ha.symm.trans hb
    exact hLI.comp f hf
  · refine le_trans Finset.card_image_le (le_trans hrank ?_)
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    intro v hv
    have hpos : 0 < pushV ℓ pw v := hv
    unfold pushV sliceMass at hpos
    by_contra hnot
    have : ∀ a, (if ℓ a = v then pw a else 0) = 0 := by
      intro a
      rw [if_neg]
      intro h
      exact hnot ⟨a, h⟩
    rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_const_zero] at hpos
    exact lt_irrefl 0 hpos
  · refine le_trans ?_ hent
    exact_mod_cast Finset.card_image_le
  · intro Kh hK σ hσ s0
    have hspan : Submodule.span (ZMod 2) (ℓ '' ((SV.image rep : Finset ι) : Set ι)) =
        Submodule.span (ZMod 2) (SV : Set V) := by
      congr 1
      ext v
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨a, ⟨u, hu, rfl⟩, rfl⟩
        rw [(hrep_spec u hu).1]
        exact hu
      · intro hv
        exact ⟨rep v, ⟨v, hv, rfl⟩, (hrep_spec v hv).1⟩
    rw [hspan]
    have hfun : gPiece ℓ pw Kh σ = acceptance (pushV ℓ pw) (labelEffect ℓ pw σ Kh) := by
      funext s
      exact label_accept ℓ pw hpw σ hσ Kh s
    rw [hfun]
    exact posterior_variance_le (pushV ℓ pw) hw hw1 η hη _ hstop _
      (labelEffect_isEffect ℓ pw hpw σ hσ Kh hK) s0


/-- The chosen stage-one coordinates have no nonempty zero-sum subset. -/
theorem independent_labels_have_nonzero_sum (ℓ : ι → V) (S : Finset ι)
    (hS : LinearIndepOn (ZMod 2) ℓ (S : Set ι))
    (T : Finset ι) (hT : T ⊆ S) (hne : T.Nonempty) :
    ∑ j ∈ T, ℓ j ≠ 0 := by
  obtain ⟨j,hj⟩ := hne
  intro h
  have hz : ∀ a ∈ T, (1 : ZMod 2) = 0 :=
    (linearIndepOn_iff'.mp hS) T (fun _ => 1) (fun _ hi => hT hi) (by simpa using h)
  exact one_ne_zero (hz j hj)

/-- With the paid stage-one scheduler, the transcript and the translated
piece have the asserted joint law, without changing the selected coordinates. -/
theorem stage1_actual_transcript_law (ℓ : ι → V) (pw : ι → ℝ)
    (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a, pw a = 1)
    (η : ℝ) (hη : 0 < η) (Kh : ι → ι → ℂ) (hKh : IsEffect Kh)
    (σ : W → ι → ℝ) (hσ : ∀ w a, σ w a * σ w a = 1) (p : W → ℝ) :
    ∃ S : Finset ι, LinearIndepOn (ZMod 2) ℓ (S : Set ι) ∧
      S.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ℓ)) ∧
      (S.card : ℝ) ≤ entropy (pushV ℓ pw) / (2 * η * Real.log 2) ∧
      (∀ w (s0 : AddChar V ℂ),
        postVar (Submodule.span (ZMod 2) (ℓ '' (S : Set ι)))
          (gPiece ℓ pw Kh (σ w)) s0 ≤ η) ∧
      ∀ w (x : ι → Bool),
        (∑ s : AddChar V ℂ,
          if ∀ j ∈ S, coord ℓ (σ w) s j = zr (x j) then
            p w / (Fintype.card V : ℝ) else 0) = p w / (2 : ℝ) ^ S.card := by
  obtain ⟨S, _, hlin, hrank, hcost, hvar⟩ :=
    stage1_with_independent_labels ℓ pw hpw hpw1 η hη
  refine ⟨S, hlin, hrank, hcost, fun w => hvar Kh hKh (σ w) (hσ w), ?_⟩
  exact stage1_read_independent ℓ S σ hσ
    (independent_labels_have_nonzero_sum ℓ S hlin) p

end
end Nightfall.GEv6.Mix
