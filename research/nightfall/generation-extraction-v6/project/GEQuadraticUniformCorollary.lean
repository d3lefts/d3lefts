import GEQuadraticInvariantSimulation
import GEQuadraticUniformStage
import GEMixDecodedReadTree

namespace Nightfall.GEv6.QuadraticTransfer
open Finset Classical Nightfall.GEv6.OneQuery Nightfall.GEv6.Mix
open Nightfall.GEv6.LocalMove Nightfall.ProductSpace.RowBound
noncomputable section

theorem bounded_quadratic_uniform_code {n : ℕ} [Nonempty (Fin n)]
    (C : Submodule (ZMod 2) (Word n))
    (f : (Fin n → Bool) → ℝ) (hd : HasProdDegreeLE f 2)
    (hb : ∀ x,0 ≤ f x ∧ f x≤1) (τ : ℝ) (hτ : 0 < τ) :
    ∃ (R : Finset (Fin n)) (est : C → ℝ),
      (∑ y : C,(f (actualBoolWord y.val)-est y)^2)/(Fintype.card C:ℝ) ≤ τ ∧
      (∀ y y' : C, (∀ i ∈ R,y.val i=y'.val i) → est y=est y') ∧
      (R.card:ℝ) ≤ min (Module.finrank (ZMod 2) C : ℝ)
        ((Real.log (n+1)/Real.log 2)/(2*quadraticConverseScale^2*τ)) := by
  let c := quadraticConverseScale
  let η := c^2*τ
  have hc : 0 < c := quadratic_converse_scale_range.1
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨w,hw,hw1,K,hK,hBorn⟩ := bounded_quadratic_realized_one_query f hd hb
  let e := finIdentityEquiv n
  let pW := fun i => w (e i)
  let K' := fun i j => K (e i) (e j)
  have hp0 (i : Fin (n+1)) : 0 ≤ pW i := (hw _).le
  have hp1 : ∑ i,pW i=1 := (Equiv.sum_comp e w).trans hw1
  have hK' : IsEffect K' := reindexed_isEffect e K hK
  have hacc (y : Word n) : actualAccept pW K' (includeIdentity y) =
      c*f (actualBoolWord y)+(1-c)/2 := by
    rw [actual_accept_is_qform pW hp0 K']
    have he : (fun i => (signedAmplitude pW (actualTranslation (includeIdentity y)) i : ℂ)) =
        fun i => (signedAmplitude w (identityPhaseSign (actualBoolWord y)) (e i) : ℂ) := by
      funext i
      unfold signedAmplitude
      rw [identity_phase_matches_word y]
    rw [he]
    change (qform (fun i j => K (e i) (e j)) (fun i => (signedAmplitude w (identityPhaseSign (actualBoolWord y)) (e i) : ℂ))).re = _
    exact (congrArg Complex.re (reindexed_qform e K (fun j =>
      (signedAmplitude w (identityPhaseSign (actualBoolWord y)) j : ℂ)))).trans (hBorn _)
  obtain ⟨S,G,hS,hRisk,hSame⟩ := uniform_code_one_query_stage (identityCode C) pW hp0 hp1 K' hK' η hη
  let eC := (identityCodeEquiv C).toEquiv
  have hident (x : C) : (eC x).val=includeIdentity x.val := rfl
  let R := (univ : Finset (Fin n)).filter (fun i => i.succ∈S)
  let μ := fun (_ : C) => 1/(Fintype.card C:ℝ)
  let G' := fun x : C => G (eC x)
  let est := fun x : C => clipUnit ((G' x-(1-c)/2)/c)
  have hcard := Fintype.card_congr eC
  have hErr : (∑ x : C, μ x*(c*f (actualBoolWord x.val)+(1-c)/2-G' x)^2) ≤ c^2*τ := by
    simp_rw [← hacc]
    simp only [μ,G',← hident]
    have he := Equiv.sum_comp eC (fun z =>
      1/(Fintype.card C:ℝ)*(actualAccept pW K' z.val-G z)^2)
    rw [he,hcard,← Finset.mul_sum]
    convert hRisk using 1 <;> (try dsimp [η]) <;> ring
  have hm := clipped_affine_inverse_mse μ (fun x : C => f (actualBoolWord x.val)) G' c τ
    (fun _ => by dsimp [μ]; positivity) (fun x => hb _) hc hErr
  refine ⟨R,est,?_,?_,?_⟩
  · convert hm using 1
    dsimp [μ,est]
    rw [← Finset.mul_sum]
    ring
  · intro x x' hx
    have hh : G' x=G' x' := by
      apply hSame
      intro i hi
      rw [hident,hident]
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro _
        simp [include_identity_zero]
      · intro hj
        rw [include_identity_succ,include_identity_succ]
        exact hx j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    simp [est,hh]
  · have hsub : R.image Fin.succ ⊆ S := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hj).2
    have hR : R.card≤S.card := by
      have hh := card_le_card hsub
      rwa [Finset.card_image_of_injective _ (Fin.succ_injective n)] at hh
    have hlog : Real.log ((n+1:ℕ):ℝ)/(2*η*Real.log 2) =
        (Real.log (n+1)/Real.log 2)/(2*c^2*τ) := by
      push_cast
      dsimp [η]
      ring
    have hh := (show (R.card:ℝ)≤S.card by exact_mod_cast hR).trans hS
    simpa only [identity_code_finrank,hlog] using hh


/-- The uniform-code refinement has a fixed paid batch with the sharper
constant. Off-code transcripts may stop with an arbitrary value. -/
theorem bounded_quadratic_uniform_read_tree {n : ℕ} [Nonempty (Fin n)]
    (C : Submodule (ZMod 2) (Word n))
    (f : (Fin n → Bool) → ℝ) (hd : HasProdDegreeLE f 2)
    (hb : ∀ x,0 ≤ f x ∧ f x≤1) (τ : ℝ) (hτ : 0 < τ) :
    ∃ k : ℕ, ∃ r : ReadTree (Fin n) Bool, Fits k r ∧
      (∑ y : C,(f (actualBoolWord y.val)-evaluateSignTree (actualBoolWord y.val) r)^2)
        / (Fintype.card C:ℝ) ≤ τ ∧
      (k:ℝ) ≤ min (Module.finrank (ZMod 2) C : ℝ)
        ((Real.log (n+1)/Real.log 2)/(2*quadraticConverseScale^2*τ)) := by
  obtain ⟨R,g,herr,hsame,hcard⟩ := bounded_quadratic_uniform_code C f hd hb τ hτ
  let out (b : Fin n → Bool) : ℝ :=
    if h : ∃ y : C, ∀ i∈R, actualBoolWord y.val i = b i then g (Classical.choose h) else 0
  let r := collectStageOne (fun b => .stop (out b)) R.toList (fun _ => false)
  have hfit : Fits R.card r := by
    simpa only [r,Finset.length_toList,add_zero] using collect_stage_one_fits
      (fun b => .stop (out b)) 0 (fun _ => trivial) R.toList (fun _ => false)
  have he (x : C) : evaluateSignTree (actualBoolWord x.val) r = g x := by
    unfold r
    rw [collect_stage_one_evaluates]
    simp only [Finset.mem_toList,evaluateSignTree]
    let b := fun i => if i∈R then actualBoolWord x.val i else false
    have hw : ∃ y : C, ∀ i∈R, actualBoolWord y.val i = b i := by
      exact ⟨x,fun i hi => (if_pos hi).symm⟩
    change out b = g x
    unfold out
    rw [dif_pos hw]
    apply hsame
    intro i hi
    have hbits := (Classical.choose_spec hw) i hi
    simp only [b,if_pos hi] at hbits
    have hcases : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
    rcases hcases ((Classical.choose hw).val i) with hl | hl <;>
      rcases hcases (x.val i) with hr | hr <;>
      simp_all [actualBoolWord]
  exact ⟨R.card,r,hfit,by simpa only [he] using herr,hcard⟩

end
end Nightfall.GEv6.QuadraticTransfer
