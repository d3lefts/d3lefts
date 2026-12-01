import CausalObservationBudget

/-! Finite-source L2 feedback tracking (Corollary 6.2).
The target is the true trajectory under the observer's own controls,
not the reference trajectory or a free evaluation of an innovation.
This file proves propagation from an actual observation-risk bound;
the history-selected policy terminal supplies that bound separately. -/
namespace Nightfall.CausalObservation
open Finset

variable {Ω : Type} [Fintype Ω]

noncomputable def squaredRisk (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x, w x * f x ^ 2

noncomputable def rms (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  Real.sqrt (squaredRisk w f)

theorem squaredRisk_nonneg (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (f : Ω → ℝ) :
    0 ≤ squaredRisk w f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)

theorem rms_sq (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (f : Ω → ℝ) :
    (rms w f)^2 = squaredRisk w f :=
  Real.sq_sqrt (squaredRisk_nonneg w hw f)

theorem weighted_cross (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (f g : Ω → ℝ) :
    (∑ x, w x*f x*g x)^2 ≤ squaredRisk w f*squaredRisk w g := by
  classical
  let A := squaredRisk w f
  let B := squaredRisk w g
  let C : ℝ := ∑ x, w x*f x*g x
  have hA : 0 ≤ A := squaredRisk_nonneg w hw f
  change C^2 ≤ A*B
  rcases hA.eq_or_lt with hz | ha
  · have hterm : ∀ x, w x*f x^2 = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun x _ => mul_nonneg (hw x) (sq_nonneg (f x)))).mp hz.symm x (mem_univ x)
    have hC : C = 0 := by
      unfold C
      apply Finset.sum_eq_zero
      intro x _
      rcases mul_eq_zero.mp (hterm x) with h | h
      · simp [h]
      · have hf : f x = 0 := by nlinarith
        simp [hf]
    rw [hC,← hz]
    norm_num
  · have hn : 0 ≤ ∑ x, w x*(A*g x-C*f x)^2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
    have he : (∑ x, w x*(A*g x-C*f x)^2) =
        A^2*B - 2*A*C*C + C^2*A := by
      calc
        _ = ∑ x, (A^2*(w x*g x^2) - (2*A*C)*(w x*f x*g x) +
            C^2*(w x*f x^2)) := Finset.sum_congr rfl fun x _ => by ring
        _ = _ := by
          simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
          rfl
    rw [he] at hn
    have hprod : 0 ≤ A*(A*B-C^2) := by nlinarith only [hn]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod ha)

theorem rms_abs_majorant (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (f g h : Ω → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpoint : ∀ x, |f x| ≤ a*|g x|+b*|h x|) :
    rms w f ≤ a*rms w g+b*rms w h := by
  classical
  let G := rms w g
  let H := rms w h
  let C : ℝ := ∑ x, w x*|g x|*|h x|
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hGs : G^2 = squaredRisk w g := rms_sq w hw g
  have hHs : H^2 = squaredRisk w h := rms_sq w hw h
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (hw x) (abs_nonneg _)) (abs_nonneg _)
  have hC2 := weighted_cross w hw (fun x => |g x|) (fun x => |h x|)
  have hAg : squaredRisk w (fun x => |g x|) = squaredRisk w g := by
    simp [squaredRisk,sq_abs]
  have hAh : squaredRisk w (fun x => |h x|) = squaredRisk w h := by
    simp [squaredRisk,sq_abs]
  rw [hAg,hAh,← hGs,← hHs] at hC2
  change C^2 ≤ G^2*H^2 at hC2
  have hC : C ≤ G*H := by
    by_contra! hc
    have hh := mul_pos (sub_pos.mpr hc)
      (show 0 < C+G*H by linarith [mul_nonneg hG hH])
    nlinarith only [hh,hC2]
  have hsq : squaredRisk w f ≤ a^2*G^2+2*a*b*C+b^2*H^2 := by
    calc
      _ ≤ ∑ x, w x*(a*|g x|+b*|h x|)^2 := by
        apply Finset.sum_le_sum
        intro x _
        have hh := pow_le_pow_left₀ (abs_nonneg (f x)) (hpoint x) 2
        rw [sq_abs] at hh
        exact mul_le_mul_of_nonneg_left hh (hw x)
      _ = _ := by
        calc
          _ = ∑ x, (a^2*(w x*g x^2)+(2*a*b)*(w x*|g x|*|h x|)+b^2*(w x*h x^2)) :=
            Finset.sum_congr rfl fun x _ => by
              calc
                _ = a^2*(w x*|g x|^2)+(2*a*b)*(w x*|g x|*|h x|)+b^2*(w x*|h x|^2) := by ring
                _ = _ := by rw [sq_abs,sq_abs]
          _ = _ := by
            simp only [Finset.sum_add_distrib,← Finset.mul_sum]
            rw [hGs,hHs]
            rfl
  have hcross := mul_le_mul_of_nonneg_left hC (show 0 ≤ 2*a*b by positivity)
  have hf := rms_sq w hw f
  have hright : 0 ≤ a*G+b*H := by positivity
  change rms w f ≤ a*G+b*H
  by_contra! hn
  have hprod := mul_pos (sub_pos.mpr hn)
    (show 0 < rms w f+(a*G+b*H) by linarith [Real.sqrt_nonneg (squaredRisk w f)])
  nlinarith only [hsq,hcross,hf,hprod]

/-- A reference state uses its own feedback; the observed state uses
the estimate. Both use exactly the same innovation at each time. -/
def referenceState (F : ℕ → ℝ → ℝ → Ω → ℝ) (π : ℕ → ℝ → ℝ)
    (init : Ω → ℝ) : ℕ → Ω → ℝ
  | 0, x => init x
  | t+1, x => F t (referenceState F π init t x)
      (π t (referenceState F π init t x)) x

def observerState (F : ℕ → ℝ → ℝ → Ω → ℝ) (π : ℕ → ℝ → ℝ)
    (init : Ω → ℝ) (est : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, x => init x
  | t+1, x => F t (observerState F π init est t x) (π t (est t x)) x

/-- Exact time-dependent recurrence, indexed from zero. -/
noncomputable def trackingBudget (ρ c e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => ρ t*trackingBudget ρ c e t+c t*e t

theorem feedback_actual_tracking (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (F : ℕ → ℝ → ℝ → Ω → ℝ) (π : ℕ → ℝ → ℝ)
    (init : Ω → ℝ) (est : ℕ → Ω → ℝ)
    (Ls Lu Lπ e : ℕ → ℝ)
    (hs0 : ∀ t, 0 ≤ Ls t) (hu0 : ∀ t, 0 ≤ Lu t)
    (hp0 : ∀ t, 0 ≤ Lπ t)
    (hs : ∀ t s z u x, |F t s u x-F t z u x| ≤ Ls t*|s-z|)
    (hu : ∀ t s u v x, |F t s u x-F t s v x| ≤ Lu t*|u-v|)
    (hp : ∀ t s z, |π t s-π t z| ≤ Lπ t*|s-z|)
    (he : ∀ t, rms w (fun x => est t x-observerState F π init est t x) ≤ e t) :
    ∀ t, rms w (fun x => est t x-referenceState F π init t x) ≤
      e t+trackingBudget (fun t => Ls t+Lu t*Lπ t) (fun t => Lu t*Lπ t) e t := by
  let z := observerState F π init est
  let s := referenceState F π init
  let ρ : ℕ → ℝ := fun t => Ls t+Lu t*Lπ t
  let c : ℕ → ℝ := fun t => Lu t*Lπ t
  have hρ : ∀ t, 0 ≤ ρ t := fun t => add_nonneg (hs0 t) (mul_nonneg (hu0 t) (hp0 t))
  have hc : ∀ t, 0 ≤ c t := fun t => mul_nonneg (hu0 t) (hp0 t)
  have hstep (t : ℕ) (x : Ω) :
      |z (t+1) x-s (t+1) x| ≤ ρ t*|z t x-s t x|+c t*|est t x-z t x| := by
    change |F t (z t x) (π t (est t x)) x-F t (s t x) (π t (s t x)) x| ≤ _
    have h1 := hs t (z t x) (s t x) (π t (est t x)) x
    have h2 := hu t (s t x) (π t (est t x)) (π t (s t x)) x
    have h3 := mul_le_mul_of_nonneg_left (hp t (est t x) (s t x)) (hu0 t)
    have h4 : |est t x-s t x| ≤ |est t x-z t x|+|z t x-s t x| := by
      calc
        _ = |(est t x-z t x)+(z t x-s t x)| := by congr 1 <;> ring
        _ ≤ _ := abs_add_le _ _
    have h5 := mul_le_mul_of_nonneg_left h4 (hc t)
    have h6 : |F t (z t x) (π t (est t x)) x-F t (s t x) (π t (s t x)) x| ≤
        |F t (z t x) (π t (est t x)) x-F t (s t x) (π t (est t x)) x|+
        |F t (s t x) (π t (est t x)) x-F t (s t x) (π t (s t x)) x| := by
      calc
        _ = |(F t (z t x) (π t (est t x)) x-F t (s t x) (π t (est t x)) x)+
          (F t (s t x) (π t (est t x)) x-F t (s t x) (π t (s t x)) x)| := by congr 1 <;> ring
        _ ≤ _ := abs_add_le _ _
    dsimp [ρ,c] at *
    nlinarith only [h1,h2,h3,h5,h6]
  have htrack (t : ℕ) : rms w (fun x => z t x-s t x) ≤ trackingBudget ρ c e t := by
    induction t with
    | zero => simp [z,s,observerState,referenceState,rms,squaredRisk,trackingBudget]
    | succ t ih =>
        have hh := rms_abs_majorant w hw (fun x => z (t+1) x-s (t+1) x)
          (fun x => z t x-s t x) (fun x => est t x-z t x) (ρ t) (c t)
          (hρ t) (hc t) (hstep t)
        exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left ih (hρ t))
          (mul_le_mul_of_nonneg_left (he t) (hc t)))
  intro t
  have hfinal := rms_abs_majorant w hw (fun x => est t x-s t x)
    (fun x => est t x-z t x) (fun x => z t x-s t x) 1 1 (by norm_num) (by norm_num)
    (fun x => by
      simpa only [one_mul] using (calc
        |est t x-s t x| = |(est t x-z t x)+(z t x-s t x)| := by congr 1 <;> ring
        _ ≤ _ := abs_add_le _ _))
  simp only [one_mul] at hfinal
  exact hfinal.trans (add_le_add (he t) (htrack t))

#print axioms Nightfall.CausalObservation.weighted_cross
#print axioms Nightfall.CausalObservation.rms_abs_majorant
#print axioms Nightfall.CausalObservation.feedback_actual_tracking
end Nightfall.CausalObservation
