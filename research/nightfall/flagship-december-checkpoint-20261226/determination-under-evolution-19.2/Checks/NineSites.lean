import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Real scalar part of the nine-site result. The reduction of marginal
data to character spectra and the interpretation as quantum states are
mathematical inputs. -/
namespace NineSites

def Feasible (a t : ℝ) : Prop :=
  0 ≤ 1+9*a+6*t ∧ 0 ≤ 1+a-2*t ∧ 0 ≤ 1-3*a+2*t

noncomputable def predict (a : ℝ) := (1 + 9*a)/18

theorem interval (a t : ℝ) : Feasible a t ↔
    max (-(1+9*a)/6) ((3*a-1)/2) ≤ t ∧ t ≤ (1+a)/2 := by
  unfold Feasible
  rw [max_le_iff]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩

theorem bias {a t : ℝ} (ok : Feasible a t) :
    |t-predict a| ≤ 4/9 ∧ |t-1/3| ≤ 2/3 := by
  obtain ⟨h₁,h₂,h₃⟩ := ok
  unfold predict
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem exact_lower (v : ℝ) :
    Feasible (1/9) (-1/3) ∧ Feasible (1/9) (5/9) ∧
    4/9 ≤ max |v-(-1/3)| |v-5/9| := by
  refine ⟨by norm_num [Feasible],by norm_num [Feasible],?_⟩
  rcases le_total (1/9 : ℝ) v with hv|hv
  · exact le_trans (by linarith [le_abs_self (v-(-1/3))]) (le_max_left _ _)
  · exact le_trans (by linarith [neg_le_abs (v-5/9)]) (le_max_right _ _)

theorem estimator_four {a t x e : ℝ} (ok : Feasible a t)
    (h : |x-a| ≤ 2*e) : |predict x - t| ≤ 4/9 + e := by
  obtain ⟨l,r⟩ := abs_le.mp (bias ok).1
  obtain ⟨p,q⟩ := abs_le.mp h
  unfold predict at *
  rw [abs_le]
  constructor <;> linarith

theorem estimator_seven {a t x e : ℝ} (ok : Feasible a t)
    (h : |x-(1+2*a+t)/4| ≤ e) :
    |(4*x-1+2/9)/5 - t| ≤ 16/45 + 4*e/5 := by
  obtain ⟨l,r⟩ := abs_le.mp (bias ok).1
  obtain ⟨p,q⟩ := abs_le.mp h
  unfold predict at *
  rw [abs_le]
  constructor <;> linarith

theorem estimator_eight {a t x e : ℝ} (ok : Feasible a t)
    (h : |x-(1+a+2*t)/4| ≤ e) :
    |(4*x-1+1/9)/4 - t| ≤ 2/9 + e := by
  obtain ⟨l,r⟩ := abs_le.mp (bias ok).1
  obtain ⟨p,q⟩ := abs_le.mp h
  unfold predict at *
  rw [abs_le]
  constructor <;> linarith

noncomputable def shift (d : ℝ) := max 0 (2*d-16/9)

theorem endpoints {d : ℝ} (l : 0 ≤ d) (r : d ≤ 4/3) :
    Feasible (1/9) (-1/3) ∧ Feasible (1/9+shift d) (-1/3+d) ∧
    0 ≤ shift d ∧ shift d ≤ 2*d/3 := by
  refine ⟨by norm_num [Feasible],?_,le_max_left _ _,?_⟩
  · unfold Feasible shift
    rcases le_total 0 (2*d-16/9) with h|h
    · rw [max_eq_right h]
      exact ⟨by linarith,by linarith,by linarith⟩
    · rw [max_eq_left h]
      exact ⟨by linarith,by linarith,by linarith⟩
  · exact max_le (by linarith) (by linarith)

theorem distances {d e : ℝ} (ed : 0 ≤ e) (hd : 0 ≤ d) (hm : d ≤ 4/3) :
    (shift d/2 ≤ 2*e ↔ d/2 ≤ 4/9+e) ∧
    (max (d/2) ((2*shift d+d)/4) ≤ 2*e ↔ d/2 ≤ min (2*e) (16/45+4*e/5)) ∧
    (d/2+shift d/4 ≤ 2*e ↔ d/2 ≤ min (2*e) (2/9+e)) ∧
    (3*d/4 ≤ 2*e ↔ d/2 ≤ 4*e/3) := by
  have b := (endpoints hd hm).2.2
  have h₁ : 0 ≤ shift d := b.1
  have h₂ : 2*d-16/9 ≤ shift d := le_max_right _ _
  have cases_h : shift d = 0 ∨ shift d = 2*d-16/9 := by
    unfold shift
    exact max_choice _ _
  simp only [max_le_iff,le_min_iff]
  rcases cases_h with hh|hh <;> constructor
  all_goals
    repeat' first | apply And.intro | apply Iff.intro | intro
    all_goals linarith
/- Revision 2. The first lemma is the combinatorial step for the joint
support promise. B describes the allowed one-bit values in a product box. -/
theorem box_edge {ι : Type*} (C : (ι → Bool) → Prop) (B : ι → Bool → Prop)
    (inside : ∀ z : ι → Bool, (∀ j, B j (z j)) → C z)
    (x y : ι → Bool) (hx : ∀ j, B j (x j)) (hy : ∀ j, B j (y j))
    (i : ι) (hne : x i ≠ y i) :
    C x ∧ ∃ z, C z ∧ x i ≠ z i ∧ ∀ j, j ≠ i → z j = x j := by
  classical
  let z := fun j => if j = i then y j else x j
  refine ⟨inside x hx, z, inside z ?_, ?_, ?_⟩
  · intro j
    by_cases eq : j = i
    · simpa [z,eq] using hy i
    · simpa [z,eq] using hx j
  · simpa [z] using hne
  · intro j hj
    simp [z,hj]

theorem residual_square (r v : ℝ) (h :
    (r = 9 ∧ v = 6) ∨ (r = 1 ∧ v = -2) ∨ (r = -3 ∧ v = 2)) :
    (v/6 - predict (r/9))^2 = 16/81 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [predict]

/- Equal contributions after summing over a sign that reverses
   the omitted Fourier term. Linearity extends this to all lost terms. -/
theorem missing_sign (u v t t' : ℝ) :
    (u+t*v)/512 + (u+t*(-v))/512 =
    (u+t'*v)/512 + (u+t'*(-v))/512 := by
  ring

theorem three_strips {a t x e : ℝ} (ok : Feasible a t)
    (h : |x - (1+3*a)/4| ≤ e) :
    |predict ((4*x-1)/3) - t| ≤ 4/9 + 2*e/3 := by
  obtain ⟨l,r⟩ := abs_le.mp (bias ok).1
  obtain ⟨p,q⟩ := abs_le.mp h
  unfold predict at *
  rw [abs_le]
  constructor <;> linarith

theorem strip_lower {d e : ℝ} (ed : 0 ≤ e) (hm : d ≤ 4/3) :
    3*shift d / 4 ≤ 2*e ↔ d/2 ≤ min (4/9+2*e/3) (2/3) := by
  unfold shift
  rw [le_min_iff]
  rcases le_total 0 (2*d-16/9) with h|h
  · rw [max_eq_right h]
    constructor
    · intro hh
      constructor <;> linarith
    · intro hh
      linarith [hh.1]
  · rw [max_eq_left h]
    constructor
    · intro hh
      constructor <;> linarith
    · intro hh
      linarith

end NineSites
#print axioms NineSites.interval
#print axioms NineSites.bias
#print axioms NineSites.exact_lower
#print axioms NineSites.estimator_four
#print axioms NineSites.estimator_seven
#print axioms NineSites.estimator_eight
#print axioms NineSites.endpoints
#print axioms NineSites.distances
#print axioms NineSites.box_edge
#print axioms NineSites.residual_square
#print axioms NineSites.missing_sign
#print axioms NineSites.three_strips
#print axioms NineSites.strip_lower
