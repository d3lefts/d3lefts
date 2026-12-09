import GEQuadraticInvariantSimulation
import GEQuadraticPaidTree
import GESlowLeakObservationCost

namespace Nightfall.GEv6.QuadraticTransfer
open Finset Classical Nightfall.GEv6.OneQuery Nightfall.GEv6.Mix
open Nightfall.GEv6.LocalMove Nightfall.ProductSpace.RowBound
open Nightfall.GEv6.ParallelOptimum
noncomputable section

def mapQuadraticTreeLeaves {I A : Type} (g : ℝ → ℝ) : ReadTree I A → ReadTree I A
  | .stop a => .stop (g a)
  | .read i next => .read i fun b => mapQuadraticTreeLeaves g (next b)

theorem quadratic_tree_map_fits {I A : Type} (g : ℝ → ℝ) (r : ReadTree I A) :
    ∀ n, Fits n r → Fits n (mapQuadraticTreeLeaves g r) := by
  induction r with
  | stop a => intro n _; cases n <;> trivial
  | read i next ih =>
    intro n h
    cases n with
    | zero => exact False.elim h
    | succ k => exact fun b => ih b k (h b)

theorem quadratic_tree_map_eval {I : Type} (x : I → Bool) (g : ℝ → ℝ) (r : ReadTree I Bool) :
    evaluateSignTree x (mapQuadraticTreeLeaves g r) = g (evaluateSignTree x r) := by
  induction r with
  | stop a => rfl
  | read i next ih => exact ih (x i)

/-- Literal original-coordinate policy and worst-case depth, as opposed to
an input-indexed set of coordinates satisfying a certificate property. -/
theorem bounded_quadratic_invariant_read_tree {n : ℕ}
    (C : Submodule (ZMod 2) (Word n)) (p : Word n → ℝ)
    (hp : ∀ y,0 ≤ p y) (hp1 : ∑ y,p y=1) (hi : ∀ y (z : C),p (y+z.val)=p y)
    (f : (Fin n → Bool) → ℝ) (hd : HasProdDegreeLE f 2)
    (hb : ∀ x,0 ≤ f x ∧ f x≤1) (τ : ℝ) (hτ : 0 < τ) :
    ∃ k : ℕ, ∃ r : ReadTree (Fin n) Bool, Fits k r ∧
      (∑ y,p y*(f (actualBoolWord y)-evaluateSignTree (actualBoolWord y) r)^2) ≤ τ ∧
      (k:ℝ) ≤ min (Module.finrank (ZMod 2) C : ℝ)
        ((Real.log (n+1)/Real.log 2)/(quadraticConverseScale^2*τ)) +
        8*(entropy (sliceMass (cosetSet C) p)/Real.log 2)/(quadraticConverseScale^2*τ)+2 := by
  let c := quadraticConverseScale
  let η := c^2*τ/2
  have hc : 0 < c := quadratic_converse_scale_range.1
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨w,hw,hw1,K,hK,hBorn⟩ := bounded_quadratic_realized_one_query f hd hb
  let e := finIdentityEquiv n
  let pW := fun i => w (e i)
  let K' := fun i j => K (e i) (e j)
  have hp0 (i : Fin (n+1)) : 0 ≤ pW i := (hw _).le
  have hw1' : ∑ i,pW i=1 := (Equiv.sum_comp e w).trans hw1
  have hK' : IsEffect K' := reindexed_isEffect e K hK
  have hacc (y : Word n) :
      actualAccept pW K' (includeIdentity y) = c*f (actualBoolWord y)+(1-c)/2 := by
    rw [actual_accept_is_qform pW hp0 K']
    have heq (i : Fin (n+1)) :
        signedAmplitude pW (actualTranslation (includeIdentity y)) i =
        signedAmplitude w (identityPhaseSign (actualBoolWord y)) (e i) := by
      unfold signedAmplitude
      rw [identity_phase_matches_word y]
    simp only [heq]
    change (qform (fun i j => K (e i) (e j))
        (fun i => (signedAmplitude w (identityPhaseSign (actualBoolWord y)) (e i) : ℂ))).re = _
    exact (congrArg Complex.re (reindexed_qform e K (fun j =>
      (signedAmplitude w (identityPhaseSign (actualBoolWord y)) j : ℂ)))).trans (hBorn _)
  have hp' : ∀ y,0 ≤ identityLaw p y := slice_nonneg includeIdentity p hp
  have hp1' : ∑ y,identityLaw p y=1 := by
    have h := Extraction.sum_sliceMass_mul (includeIdentity (n := n)) p (fun _ => (1 : ℝ))
    simpa only [identityLaw,mul_one,hp1] using h
  obtain ⟨S,m,hR,hB⟩ := invariant_source_simulator_tight_budget (identityCode C)
    (identityLaw p) hp' hp1' (identity_law_invariant C p hi) pW hp0 hw1' K' hK' η hη
  obtain ⟨r,hfit,hev⟩ := actual_source_estimate_tree (identityCode C)
    S pW K' (identityLaw p) m
  let G := fun y => actualSourceEstimate (identityCode C) S pW K' (identityLaw p) m (includeIdentity y)
  let clip := fun a => clipUnit ((a-(1-c)/2)/c)
  have herr : (∑ y,p y*(c*f (actualBoolWord y)+(1-c)/2-G y)^2) ≤ c^2*τ := by
    let F := fun y => (actualAccept pW K' y -
      actualSourceEstimate (identityCode C) S pW K' (identityLaw p) m y)^2
    have h := Extraction.sum_sliceMass_mul (includeIdentity (n := n)) p F
    have hg : (∑ y,p y*(actualAccept pW K' (includeIdentity y)-G y)^2) ≤ 2*η := h.ge.trans hR
    simpa only [hacc,show 2*η=c^2*τ by dsimp [η]; ring] using hg
  refine ⟨S.card+2*m,mapQuadraticTreeLeaves clip (eraseIdentityRead r),
    quadratic_tree_map_fits _ _ _ (erase_identity_fits _ _ hfit),?_,?_⟩
  · simp_rw [quadratic_tree_map_eval,erase_identity_eval,hev]
    exact clipped_affine_inverse_mse p _ G c τ hp (fun y => hb _) hc herr
  · have hlog : Real.log (n+1)/(2*η*Real.log 2) =
        (Real.log (n+1)/Real.log 2)/(c^2*τ) := by dsimp [η]; ring
    have hB' : 4*(entropy (sliceMass (cosetSet C) p)/Real.log 2)/η =
        8*(entropy (sliceMass (cosetSet C) p)/Real.log 2)/(c^2*τ) := by
      dsimp [η]
      have hden : c^2*τ ≠ 0 := by positivity
      field_simp <;> ring
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ,identity_code_finrank,
      identity_coset_entropy,hlog,hB'] using hB

end
end Nightfall.GEv6.QuadraticTransfer
