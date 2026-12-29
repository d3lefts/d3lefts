import VolumeII.Base
import Mathlib.Algebra.Order.Archimedean.Real.Basic
/-! Chapters 14–15. Backlog is offered demand. The queue calculation
does not identify clipped occupancy with demand. -/
noncomputable section
namespace VolumeII.Dynamics
open Finset
def Bounded (a drain C : ℝ) := ∀ x : ℕ → ℝ, x 0 = 0 →
    (∀ n, x (n+1) ≤ max 0 (x n+a-drain)) → ∀ n, x n+a ≤ C

theorem capacity (a d C : ℝ) : Bounded a d C ↔ a ≤ C ∧ a ≤ d := by
  constructor
  · intro h
    have b := h (fun _ => 0) rfl (fun _ => le_max_left ..) 0
    refine ⟨by simpa using b,?_⟩
    by_contra! less
    obtain ⟨n,hn⟩ := exists_nat_gt ((C-a)/(a-d))
    have e := (div_lt_iff₀ (sub_pos.mpr less)).mp hn
    have k := h (fun n => n*(a-d)) (by simp) (by
      intro m
      apply le_trans _ (le_max_right _ _)
      push_cast;exact le_of_eq (by ring)) n
    linarith
  · rintro ⟨c,g⟩ x x0 step n
    have z : x n ≤ 0 := by
      induction n with
      | zero => exact x0.le
      | succ n ih => exact (step n).trans (max_le (by simp) (by linarith))
    linarith

def backlog : List ℝ → ℝ
  | [] => 0
  | x::xs => max 0 (backlog xs+x)

/-- Most recent weight first. All nonempty suffixes in chronological order
become prefixes in this representation. -/
theorem suffix (w : List ℝ) (k : ℝ) :
    backlog w ≤ k ↔ ∀ a b, w = a++b → a.sum ≤ k := by
  induction w generalizing k with
  | nil => simp [backlog]
  | cons x w ih =>
    rw [backlog,max_le_iff,←le_sub_iff_add_le,ih]
    constructor
    · rintro ⟨l,g⟩ a b h
      cases a with
      | nil => simpa
      | cons y a =>
        obtain ⟨rfl,e⟩ := List.cons.inj h
        rw [List.sum_cons]
        linarith [g _ _ e]
    · intro h
      refine ⟨by simpa using h [] (x::w) rfl,fun a b e => ?_⟩
      have m := h (x::a) b (by simp [e])
      rw [List.sum_cons] at m
      linarith

theorem serial :
    (8 : ℚ) + max 0 (8-6) = 10 ∧ min (8:ℚ) 10 = 8 ∧ (10:ℚ)-8 = 2 ∧
    (6:ℚ) + max 0 (6-7) = 6 ∧ max (0:ℚ) (2+4-8) = 0 := by norm_num

theorem stale {X : Type} [Nontrivial X] (choice : X) :
    ∃ alive : Set X, alive.Nonempty ∧ choice ∉ alive := by
  obtain ⟨x,h⟩ := exists_ne choice
  exact ⟨{x},⟨x,rfl⟩,fun e => h (Eq.symm e)⟩

theorem traffic (f g : ℝ) :
    f = max (f-g) 0 + min f g ∧ f+g = |f-g| + 2*min f g := by
  rcases le_total f g with h|h
  · rw [min_eq_left h,abs_of_nonpos (by linarith),max_eq_right (by linarith)]
    constructor <;> linarith
  · rw [min_eq_right h,abs_of_nonneg (by linarith),max_eq_left (by linarith)]
    constructor <;> linarith

def gamma {X Y : Type} [Sub Y] (π : X → Y) (p : X → X) (q : Y → Y) (x : X) :=
  π (p x) - q (π x)

theorem cocycle {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (π : X → Y) (σ : Y →+ Z) (p : X → X) (q : Y → Y) (r : Z → Z) (x : X) :
    gamma (σ ∘ π) p r x = σ (gamma π p q x) + gamma σ q r (π x) := by
  simp [gamma,sub_eq_add_neg,add_assoc]

theorem cancellation {I : Type} [Fintype I] (J : I → ℝ) :
    (∑ i, max (J i) 0) - max (∑ i, J i) 0 =
      min (∑ i, max (J i) 0) (∑ i, max (-J i) 0) := by
  have e : ∑ i, J i = (∑ i, max (J i) 0) - ∑ i, max (-J i) 0 := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases le_total 0 (J i) with h|h
    · rw [max_eq_left h,max_eq_right (by linarith)];ring
    · rw [max_eq_right h,max_eq_left (by linarith)];ring
  rw [e]
  linarith [(traffic (∑ i, max (J i) 0) (∑ i, max (-J i) 0)).1]

theorem current {V W U : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    (M : V →+ W) (J : V →+ U) :
    Determines M J ↔ ∀ v, M v = 0 → J v = 0 := by
  constructor
  · intro h v e
    simpa using h v 0 (by simpa)
  · intro h v w e
    exact sub_eq_zero.mp (by simpa using h (v-w) (by simp [e]))

/-- The integrated trajectory comparison, with the norms and absolute flux
estimate supplied by the coherent model. -/
theorem first_exit (p amp I rootRank flux symm first : ℝ)
    (n : 0 ≤ amp) (b : amp ≤ I) (q : p = amp^2)
    (cross : flux ≤ rootRank * I^2)
    (out : first ≤ (p+flux)/2+symm) (prob : first ≤ 1) :
    p ≤ I^2 ∧ first ≤ min 1 ((1+rootRank)*I^2/2+symm) := by
  have e : p ≤ I^2 := by nlinarith
  exact ⟨e,le_min prob (by linarith)⟩

theorem product_mass (weight z : List ℝ) (l : weight.length = z.length) :
    (List.zipWith (· * ·) weight z).prod = weight.prod*z.prod := by
  induction weight generalizing z with
  | nil => cases z <;> simp_all
  | cons x xs ih =>
    cases z with
    | nil => simp at l
    | cons y ys =>
      simp at l
      simp [ih ys l];ring
end VolumeII.Dynamics
