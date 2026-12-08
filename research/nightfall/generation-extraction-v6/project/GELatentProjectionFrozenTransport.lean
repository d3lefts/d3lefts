import GELatentProjectionUnreadDichotomy

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.Mixture Nightfall.ProductSpace.Transfer
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype T]

/-- Frozen rows do not alter expectations of already sectioned targets. -/
theorem frozen_rows_pexp_eq
    (P : T → I → A → ℝ) (hP1 : ∀ θ i,∑ a,P θ i a=1)
    (θ : T) (B : Finset I) (f : (I → A) → ℝ)
    (hInv : ∀ i ∈ B, Inv f i) :
    pexp (Qd P B θ) f = pexp (P θ) f := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    congr 1
    funext i a
    simp [Qd]
  | @insert i B hi ih =>
    have he : Qd P (insert i B) θ = Function.update (Qd P B θ) i
        (fun a => if a = (aStar : A) then 1 else 0) := by
      funext j a
      by_cases hj : j=i
      · subst j
        simp [Qd]
      · simp [Qd,hj,Function.update_of_ne hj]
    have hs : ∑ a : A, (if a = (aStar : A) then (1:ℝ) else 0) = 1 := by simp
    rw [he,pexp_update_inv _ i _ (by simpa [Qd,hi] using hP1 θ i) hs f
      (hInv i (mem_insert_self i B))]
    exact ih (fun j hj => hInv j (mem_insert_of_mem hj))

theorem frozen_rows_mvar_eq
    (P : T → I → A → ℝ) (hP1 : ∀ θ i,∑ a,P θ i a=1)
    (B : Finset I) (v : T → ℝ) (f : (I → A) → ℝ)
    (hf : ∀ i ∈ B, Inv f i) :
    mvar (Qd P B) v f = mvar P v f := by
  have hm : mmean (Qd P B) v f = mmean P v f := by
    unfold mmean Ex
    simp_rw [frozen_rows_pexp_eq P hP1 _ B f hf]
  unfold mvar Ex
  rw [hm]
  exact Finset.sum_congr rfl fun θ _ => congrArg (fun a => v θ*a)
    (frozen_rows_pexp_eq P hP1 θ B _ (fun i hi x b => by rw [hf i hi x b]))

/-- The actual squared resampling charge on an unread coordinate is
unchanged by freezing already read coordinates. -/
theorem frozen_rows_pinfl_unread_eq
    (P : T → I → A → ℝ) (hP1 : ∀ θ i,∑ a,P θ i a=1)
    (θ : T) (B : Finset I) (f : (I → A) → ℝ)
    (hf : ∀ i ∈ B, Inv f i) (j : I) (hj : j ∉ B) :
    pinfl (Qd P B θ) f j = pinfl (P θ) f j := by
  classical
  let F (b : A) (x : I → A) := (f x-f (Function.update x j b))^2/2
  have hpin (p : I → A → ℝ) :
      pinfl p f j = ∑ b,p j b*pexp p (F b) := by
    unfold pinfl pexp
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by dsimp [F]; ring
  simp_rw [hpin]
  apply Finset.sum_congr rfl
  intro b _
  rw [show Qd P B θ j b = P θ j b by simp [Qd,hj]]
  apply congrArg (fun x => P θ j b*x)
  apply frozen_rows_pexp_eq P hP1 θ B
  intro i hi x a
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  have hji : j ≠ i := fun h => hij h.symm
  have he : Function.update (Function.update x i a) j b =
      Function.update (Function.update x j b) i a := by
    funext k
    by_cases hk : k=i
    · subst k
      simp [Function.update_of_ne hij]
    · by_cases hk' : k=j
      · subst k
        simp [Function.update_of_ne hji]
      · simp [Function.update_of_ne hk,Function.update_of_ne hk']
  unfold F
  rw [he,hf i hi x a,hf i hi (Function.update x j b) a]

end
end Nightfall.GEv6.LatentProjection
