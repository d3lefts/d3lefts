import GEQuadraticUniversalConverse
import GEInvariantSimulatorPaid
import GEQuadraticQueryTransfer

namespace Nightfall.GEv6.QuadraticTransfer
open Finset Nightfall.GEv6.OneQuery Nightfall.GEv6.Mix
open Nightfall.GEv6.LocalMove Nightfall.GEv6.ParallelOptimum
open Nightfall.ProductSpace.RowBound Nightfall.GEv6.CharacterMarginals
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem reindexed_qform (e : J ≃ I) (K : I → I → ℂ) (z : I → ℂ) :
    qform (fun i j => K (e i) (e j)) (fun i => z (e i)) = qform K z := by
  unfold qform
  calc
    (∑ j, ∑ k, star (z (e j)) * K (e j) (e k) * z (e k)) =
        ∑ j, ∑ k, star (z (e j)) * K (e j) k * z k := by
      apply Finset.sum_congr rfl
      intro j _
      exact Equiv.sum_comp e (fun k => star (z (e j)) * K (e j) k * z k)
    _ = _ := Equiv.sum_comp e (fun i => ∑ k, star (z i) * K i k * z k)

theorem reindexed_isEffect (e : J ≃ I) (K : I → I → ℂ) (hK : IsEffect K) :
    IsEffect (fun i j => K (e i) (e j)) where
  herm := fun i j => hK.herm (e i) (e j)
  nonneg := by
    intro z
    let w := fun i => z (e.symm i)
    have hx := hK.nonneg w
    rw [← reindexed_qform e K w] at hx
    simpa [w] using hx
  le_one := by
    intro z
    let w := fun i => z (e.symm i)
    have h := reindexed_qform e K w
    have hx := hK.le_one w
    rw [← h, ← Equiv.sum_comp e (fun i => ‖w i‖^2)] at hx
    simpa [w] using hx

def finIdentityEquiv (n : ℕ) : Fin (n+1) ≃ Option (Fin n) where
  toFun := Fin.cases none some
  invFun := fun i => i.elim 0 Fin.succ
  left_inv := fun i => Fin.cases rfl (fun _ => rfl) i
  right_inv := fun i => by cases i <;> rfl

theorem identity_phase_matches_word {n : ℕ} (y : Word n) :
    ∀ j : Fin (n+1), actualTranslation (includeIdentity y) j =
      identityPhaseSign (actualBoolWord y) (finIdentityEquiv n j) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [actualTranslation,include_identity_zero,identityPhaseSign,finIdentityEquiv,sgn]
  · have hz : y i=0 ∨ y i=1 := (by decide : ∀ t : ZMod 2,t=0 ∨ t=1) (y i)
    rcases hz with h | h <;>
      simp [actualTranslation,include_identity_succ,actualBoolWord,identityPhaseSign,finIdentityEquiv,boolSign,sgn,h]

theorem actual_accept_is_qform {n : ℕ} [Nonempty (Fin n)] (w : Fin n → ℝ)
    (hw : ∀ i,0 ≤ w i) (K : Fin n → Fin n → ℂ) (y : Word n) :
    actualAccept w K y =
      (qform K (fun i => (signedAmplitude w (actualTranslation y) i : ℂ))).re := by
  have hh := qform_gram_eq w hw K (fun i => (actualTranslation y i : ℂ))
  have he : (fun i => (signedAmplitude w (actualTranslation y) i : ℂ)) =
    fun i => ((Real.sqrt (w i) : ℝ) : ℂ)*(actualTranslation y i : ℂ) :=
    funext fun i => Complex.ofReal_mul _ _
  rw [he,← hh]
  unfold actualAccept accept qform
  simp only [Complex.re_sum,Complex.star_def,Complex.conj_ofReal,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The actual invariant-law corollary includes both the dimension and
identity-adjusted logarithmic cap on the first batch of paid coordinates. -/
theorem bounded_quadratic_invariant_simulation {n : ℕ} [Nonempty (Fin n)]
    (C : Submodule (ZMod 2) (Word n)) (p : Word n → ℝ)
    (hp : ∀ y,0 ≤ p y) (hp1 : ∑ y,p y=1) (hi : ∀ y (c : C), p (y+c.val)=p y)
    (f : (Fin n → Bool) → ℝ) (hd : HasProdDegreeLE f 2)
    (hb : ∀ x,0 ≤ f x ∧ f x≤1) (τ : ℝ) (hτ : 0 < τ) :
    ∃ (R : Word n → Finset (Fin n)) (est : Word n → ℝ),
      (∑ y,p y*(f (actualBoolWord y)-est y)^2) ≤ τ ∧
      (∀ y y', (∀ i ∈ R y,y i=y' i) → est y=est y') ∧
      ∀ y, ((R y).card:ℝ) ≤
        min (Module.finrank (ZMod 2) C : ℝ)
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
  have hw0 (i : Fin (n+1)) : 0 ≤ pW i := (hw _).le
  have hw1' : ∑ i,pW i=1 := (Equiv.sum_comp e w).trans hw1
  have hK' : IsEffect K' := reindexed_isEffect e K hK
  have hacc (y : Word n) :
      actualAccept pW K' (includeIdentity y) = c*f (actualBoolWord y)+(1-c)/2 := by
    rw [actual_accept_is_qform pW hw0 K']
    have hsign : (fun i => (signedAmplitude pW (actualTranslation (includeIdentity y)) i : ℂ)) =
        fun i => (signedAmplitude w (identityPhaseSign (actualBoolWord y)) (e i) : ℂ) := by
      funext i
      unfold signedAmplitude
      rw [identity_phase_matches_word y]
    rw [hsign]
    change (qform (fun i j => K (e i) (e j)) (fun i => (signedAmplitude w (identityPhaseSign (actualBoolWord y)) (e i) : ℂ))).re = _
    exact (congrArg Complex.re (reindexed_qform e K (fun j =>
      (signedAmplitude w (identityPhaseSign (actualBoolWord y)) j : ℂ)))).trans (hBorn _)
  obtain ⟨S,k,hrisk,hcount⟩ := invariant_source_simulator_paid C p hp hp1 hi pW hw0 hw1' K' hK' η hη
  let G := fun y => actualSourceEstimate (identityCode C) S pW K' (identityLaw p) k (includeIdentity y)
  let R := paidInvariantReadSet C S p k
  let est := fun y => clipUnit ((G y-(1-c)/2)/c)
  have hr : (∑ y,p y*(c*f (actualBoolWord y)+(1-c)/2-G y)^2) ≤ c^2*τ := by
    simp_rw [hacc] at hrisk
    convert hrisk using 1 <;> dsimp [G,η] <;> ring
  refine ⟨R,est,clipped_affine_inverse_mse p _ G c τ hp (fun y => hb _) hc hr,?_,?_⟩
  · intro y y' h
    have hh : G y=G y' :=
      paid_invariant_estimate_congr C S pW K' p k y y' h
    simp only [est,hh]
  · intro y
    have hden : 0 < c^2*τ := by positivity
    have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : Real.log (n+1)/(2*η*Real.log 2) =
        (Real.log (n+1)/Real.log 2)/(c^2*τ) := by
      dsimp [η]
      field_simp <;> ring
    have hB : 4*(entropy (sliceMass (cosetSet C) p)/Real.log 2)/η =
        8*(entropy (sliceMass (cosetSet C) p)/Real.log 2)/(c^2*τ) := by
      dsimp [η]
      field_simp <;> ring
    simpa only [hlog,hB] using hcount y

end
end Nightfall.GEv6.QuadraticTransfer
