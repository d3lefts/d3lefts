import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! All-depth binary line-parity characterization. The nested ternary grid
lists sites recursively; the nested binary grid is the coefficient basis.
This is independent of the order-four mask encoding. -/
namespace Nightfall.GEv6.TensorAxis

def Sites : ℕ → Type
  | 0 => PUnit
  | L + 1 => Fin 3 × Sites L

def BasisSites : ℕ → Type
  | 0 => PUnit
  | L + 1 => Fin 2 × BasisSites L

def embed : (L : ℕ) → BasisSites L → Sites L
  | 0, p => p
  | L + 1, (i, x) => (Fin.castLE (by decide) i, embed L x)

def restrict (L : ℕ) (w : Sites L → ZMod 2) : BasisSites L → ZMod 2 :=
  fun x => w (embed L x)

def branch (a b : ZMod 2) (i : Fin 3) : ZMod 2 :=
  if i = 0 then a else if i = 1 then b else a+b

def evaluate : (L : ℕ) → (BasisSites L → ZMod 2) → Sites L → ZMod 2
  | 0, q, x => q x
  | L + 1, q, (i, x) =>
    branch (evaluate L (fun y => q (0, y)) x)
      (evaluate L (fun y => q (1, y)) x) i

def AxisParity : (L : ℕ) → (Sites L → ZMod 2) → Prop
  | 0, _ => True
  | L + 1, w =>
    (∀ x : Sites L, w (0,x) + w (1,x) + w (2,x) = 0) ∧
      ∀ i : Fin 3, AxisParity L (fun x : Sites L => w (i,x))

private theorem add_self_zero (x : ZMod 2) : x+x=0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem parity_eq_third (a b c : ZMod 2) (h : a+b+c=0) : a+b=c := by
  have hp := congrArg (fun z : ZMod 2 => z+c) h
  rw [add_assoc, add_self_zero, add_zero, zero_add] at hp
  exact hp

theorem axis_parity_add (L : ℕ) (a b : Sites L → ZMod 2)
    (ha : AxisParity L a) (hb : AxisParity L b) :
    AxisParity L (fun x => a x + b x) := by
  induction L with
  | zero => trivial
  | succ L ih =>
    change (_ ∧ _) at ha hb ⊢
    refine ⟨?_, fun i => ih _ _ (ha.2 i) (hb.2 i)⟩
    intro x
    calc
      (a (0,x) + b (0,x)) + (a (1,x) + b (1,x)) + (a (2,x) + b (2,x)) =
          (a (0,x) + a (1,x) + a (2,x)) + (b (0,x) + b (1,x) + b (2,x)) := by ring
      _ = 0 := by rw [ha.1 x, hb.1 x, add_zero]

theorem evaluate_axis_parity (L : ℕ) (q : BasisSites L → ZMod 2) :
    AxisParity L (evaluate L q) := by
  induction L with
  | zero => trivial
  | succ L ih =>
    change (_ ∧ _)
    let a := evaluate L (fun y => q (0,y))
    let b := evaluate L (fun y => q (1,y))
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    refine ⟨?_, ?_⟩
    · intro x
      change branch (a x) (b x) 0 + branch (a x) (b x) 1 + branch (a x) (b x) 2 = 0
      simpa [branch, h10, h20, h21] using add_self_zero (a x+b x)
    · intro i
      change AxisParity L (fun x => branch (a x) (b x) i)
      fin_cases i
      · simpa [branch] using ih (fun y => q (0,y))
      · simpa [branch, h10] using ih (fun y => q (1,y))
      · simpa [branch, h20, h21] using
          axis_parity_add L a b (ih (fun y => q (0,y))) (ih (fun y => q (1,y)))

theorem restrict_evaluate (L : ℕ) (q : BasisSites L → ZMod 2) :
    restrict L (evaluate L q) = q := by
  induction L with
  | zero => rfl
  | succ L ih =>
    funext z
    change Fin 2 × BasisSites L at z
    obtain ⟨i, x⟩ := z
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    fin_cases i
    · change branch (restrict L (evaluate L (fun y => q (0,y))) x)
          (restrict L (evaluate L (fun y => q (1,y))) x) (0 : Fin 3) = q (0,x)
      rw [ih, ih]
      simp [branch]
    · change branch (restrict L (evaluate L (fun y => q (0,y))) x)
          (restrict L (evaluate L (fun y => q (1,y))) x) (1 : Fin 3) = q (1,x)
      rw [ih, ih]
      simp [branch, h10]

theorem evaluate_restrict (L : ℕ) (w : Sites L → ZMod 2) (hw : AxisParity L w) :
    evaluate L (restrict L w) = w := by
  induction L with
  | zero => rfl
  | succ L ih =>
    change (_ ∧ _) at hw
    funext z
    change Fin 3 × Sites L at z
    obtain ⟨i,x⟩ := z
    have h0 : (Fin.castLE (by decide) (0 : Fin 2) : Fin 3) = 0 := by decide
    have h1 : (Fin.castLE (by decide) (1 : Fin 2) : Fin 3) = 1 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    change branch (evaluate L (restrict L (fun y => w (Fin.castLE (by decide) (0 : Fin 2), y))) x)
      (evaluate L (restrict L (fun y => w (Fin.castLE (by decide) (1 : Fin 2), y))) x) i = w (i,x)
    rw [h0, h1, ih _ (hw.2 0), ih _ (hw.2 1)]
    fin_cases i
    · simp [branch]
    · simp [branch, h10]
    · simpa [branch, h20, h21] using parity_eq_third (w (0,x)) (w (1,x)) (w (2,x)) (hw.1 x)

theorem axis_parity_iff_evaluation (L : ℕ) (w : Sites L → ZMod 2) :
    AxisParity L w ↔ ∃ q : BasisSites L → ZMod 2, evaluate L q = w := by
  constructor
  · intro hw
    exact ⟨restrict L w, evaluate_restrict L w hw⟩
  · rintro ⟨q,rfl⟩
    exact evaluate_axis_parity L q

theorem evaluation_injective (L : ℕ) : Function.Injective (evaluate L) := by
  intro q r h
  have e := congrArg (restrict L) h
  simpa only [restrict_evaluate] using e

end Nightfall.GEv6.TensorAxis
