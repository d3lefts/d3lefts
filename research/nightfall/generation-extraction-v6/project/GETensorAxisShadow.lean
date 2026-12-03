import GETensorAxisCode
import GEShadowParityWyner
import GERobustProjection

/-! The all-depth parity-to-Wyner reduction for the original scalar sites.
Only three-coordinate parity events are needed for the support step. -/
namespace Nightfall.GEv6.TensorAxis
open Finset
open Nightfall.ProductSpace.Mixture
open Nightfall.Route1Polylog

instance sitesFintype : (L : ℕ) → Fintype (Sites L)
  | 0 => inferInstanceAs (Fintype PUnit)
  | L+1 => by
    letI := sitesFintype L
    exact inferInstanceAs (Fintype (Fin 3 × Sites L))

instance basisSitesFintype : (L : ℕ) → Fintype (BasisSites L)
  | 0 => inferInstanceAs (Fintype PUnit)
  | L+1 => by
    letI := basisSitesFintype L
    exact inferInstanceAs (Fintype (Fin 2 × BasisSites L))

noncomputable instance (L : ℕ) : DecidableEq (Sites L) := Classical.decEq _
noncomputable instance (L : ℕ) : DecidableEq (BasisSites L) := Classical.decEq _

def AxisLine : ℕ → Type
  | 0 => Empty
  | L+1 => Sites L ⊕ (Fin 3 × AxisLine L)

def onLine : (L : ℕ) → AxisLine L → Fin 3 → Sites L
  | 0, a, _ => nomatch a
  | L+1, Sum.inl x, i => (i,x)
  | L+1, Sum.inr (j,a), i => (j,onLine L a i)

theorem on_line_injective (L : ℕ) (a : AxisLine L) : Function.Injective (onLine L a) := by
  induction L with
  | zero => exact nomatch a
  | succ L ih =>
    change Sites L ⊕ (Fin 3 × AxisLine L) at a
    rcases a with x | ⟨j,a⟩
    · intro i k h
      exact congrArg Prod.fst h
    · intro i k h
      exact ih a (congrArg Prod.snd h)

def lineParity (L : ℕ) (a : AxisLine L) (w : Sites L → ZMod 2) : ZMod 2 :=
  w (onLine L a 0) + w (onLine L a 1) + w (onLine L a 2)

theorem axis_parity_iff_line_parity (L : ℕ) (w : Sites L → ZMod 2) :
    AxisParity L w ↔ ∀ a : AxisLine L, lineParity L a w = 0 := by
  induction L with
  | zero =>
    constructor
    · intro _ a
      exact nomatch a
    · intro _
      trivial
  | succ L ih =>
    change ((_ ∧ _) ↔ _)
    constructor
    · rintro ⟨h0,h1⟩ a
      change Sites L ⊕ (Fin 3 × AxisLine L) at a
      rcases a with t | ⟨j,a⟩
      · exact h0 t
      · exact (ih (fun i => w (j,i))).mp (h1 j) a
    · intro h
      exact ⟨fun t => h (Sum.inl t),
        fun j => (ih (fun i => w (j,i))).mpr (fun a => h (Sum.inr (j,a)))⟩

noncomputable def oddLineMass (L : ℕ) (p : (Sites L → ZMod 2) → ℝ) (a : AxisLine L) : ℝ := by
  classical
  exact ∑ w, if lineParity L a w ≠ 0 then p w else 0

theorem axis_support_of_zero_line_mass (L : ℕ) (p : (Sites L → ZMod 2) → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hchecks : ∀ a, oddLineMass L p a = 0)
    (w : Sites L → ZMod 2) (hw : 0 < p w) : AxisParity L w := by
  classical
  apply (axis_parity_iff_line_parity L w).mpr
  intro a
  by_contra hn
  have h : (if lineParity L a w ≠ 0 then p w else (0:ℝ)) ≤ oddLineMass L p a := by
    unfold oddLineMass
    apply Finset.single_le_sum _ (mem_univ w)
    intro y _
    split <;> first | exact hp y | exact le_rfl
  simp only [if_pos hn, hchecks a] at h
  exact (not_lt_of_ge h) hw

theorem axis_parity_no_single_flip (L : ℕ) (w z : Sites (L+1) → ZMod 2)
    (hw : AxisParity (L+1) w) (hz : AxisParity (L+1) z)
    (i : Sites (L+1)) (h : ∀ j, j ≠ i → w j = z j) : w i = z i := by
  change (_ ∧ _) at hw hz
  change Fin 3 × Sites L at i
  obtain ⟨i,t⟩ := i
  have hcoord {a b : Fin 3} (hab : a ≠ b) : (a,t) ≠ (b,t) :=
    fun e => hab (congrArg Prod.fst e)
  have hh := (hw.1 t).trans (hz.1 t).symm
  fin_cases i
  · rw [h (1,t) (hcoord (by decide)), h (2,t) (hcoord (by decide))] at hh
    exact add_right_cancel (add_right_cancel hh)
  · rw [h (0,t) (hcoord (by decide)), h (2,t) (hcoord (by decide))] at hh
    exact add_left_cancel (add_right_cancel hh)
  · rw [h (0,t) (hcoord (by decide)), h (1,t) (hcoord (by decide))] at hh
    exact add_left_cancel hh

theorem axis_matching_law_wyner_entropy (L : ℕ) (p : (Sites (L+1) → ZMod 2) → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1)
    (hchecks : ∀ a, oddLineMass (L+1) p a = 0) :
    wynerCI p = entropy (fun q : BasisSites (L+1) → ZMod 2 => p (evaluate (L+1) q)) := by
  classical
  have hs (w) (hw : 0 < p w) : AxisParity (L+1) w :=
    axis_support_of_zero_line_mass (L+1) p hp hchecks w hw
  have hsep : NoSingleFlipSupport p := fun w z hw hz i h =>
    axis_parity_no_single_flip L w z (hs w hw) (hs z hz) i h
  rw [wyner_eq_entropy_of_no_single_flip p hp hp1 hsep]
  let S := Finset.univ.image (evaluate (L+1))
  unfold entropy
  calc
    _ = ∑ w ∈ S, Real.negMulLog (p w) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro w _ hn
      have hz : p w = 0 := by
        apply le_antisymm _ (hp w)
        by_contra! hw
        obtain ⟨q,hq⟩ := (axis_parity_iff_evaluation (L+1) w).mp (hs w hw)
        exact hn (Finset.mem_image.mpr ⟨q,mem_univ q,hq⟩)
      simp [hz, Real.negMulLog]
    _ = _ := by
      unfold S
      rw [Finset.sum_image (fun _ _ _ _ h => evaluation_injective (L+1) h)]

theorem axis_eval_reference_zero_line_mass (L : ℕ) (q : (BasisSites L → ZMod 2) → ℝ)
    (a : AxisLine L) : oddLineMass L (finiteEntropyPush (evaluate L) q) a = 0 := by
  classical
  unfold oddLineMass finiteEntropyPush
  apply Finset.sum_eq_zero
  intro w _
  split
  next h =>
    apply Finset.sum_eq_zero
    intro x _
    split
    next he =>
      subst w
      exact (h ((axis_parity_iff_line_parity L (evaluate L x)).mp (evaluate_axis_parity L x) a)).elim
    next => rfl
  next => rfl

/-- All positive-depth scalar-coordinate matching laws have the exact
Wyner-to-hidden-entropy reduction once the three-site parity events match
the reference code law. No tensor-rank characterization is assumed. -/
theorem axis_matching_reference_wyner_entropy (L : ℕ)
    (q0 : (BasisSites (L+1) → ZMod 2) → ℝ) (p : (Sites (L+1) → ZMod 2) → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1)
    (hm : ∀ a, oddLineMass (L+1) p a =
      oddLineMass (L+1) (finiteEntropyPush (evaluate (L+1)) q0) a) :
    wynerCI p = entropy (fun q : BasisSites (L+1) → ZMod 2 => p (evaluate (L+1) q)) :=
  axis_matching_law_wyner_entropy L p hp hp1
    (fun a => (hm a).trans (axis_eval_reference_zero_line_mass (L+1) q0 a))

end Nightfall.GEv6.TensorAxis
