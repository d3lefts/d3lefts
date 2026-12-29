import VolumeII.Control
/-! Chapters 11–12. Stopping after eligibility, setup cuts and staffing. -/
namespace VolumeII.Decision
open Finset
variable {B I Y : Type}

inductive Within (next : B → I → Y → B → Prop) (split : B → I → Prop)
    (guard : B → ℝ) (price : I → ℝ) : B → ℝ → Prop
  | stop (b r) (ok : guard b ≤ r) : Within next split guard price b r
  | read (b r i) (ok : split b i)
      (tail : ∀ y d, next b i y d → Within next split guard price d (r-price i)) :
      Within next split guard price b r

theorem stopping (next : B → I → Y → B → Prop) (split : B → I → Prop)
    (g : B → ℝ) (p : I → ℝ) (b : B) (r : ℝ) :
    Within next split g p b r ↔ g b ≤ r ∨ ∃ i, split b i ∧
       ∀ y d, next b i y d → Within next split g p d (r-p i) := by
  constructor
  · intro w
    cases w with
    | stop _ _ a => exact .inl a
    | read _ _ i a h => exact .inr ⟨i,a,h⟩
  · rintro (a|⟨i,a,h⟩)
    · exact .stop _ _ a
    · exact .read _ _ i a h

theorem bellman_exact (next : B → I → Y → B → Prop) (split : B → I → Prop)
    (g : B → ℝ) (p : I → ℝ) (size : B → ℕ)
    (dec : ∀ b i y d, split b i → next b i y d → size d < size b)
    (v : B → ℝ) (eqn : ∀ b r, v b ≤ r ↔ g b ≤ r ∨
      ∃ i, split b i ∧ ∀ y d, next b i y d → v d ≤ r-p i) (b : B) (r : ℝ) :
    Within next split g p b r ↔ v b ≤ r := by
  induction b using WellFounded.induction (measure size).wf generalizing r with
  | h b ih =>
    rw [stopping,eqn]
    apply or_congr_right
    apply exists_congr
    intro i
    apply and_congr_right
    intro t
    exact forall_congr' fun y => forall_congr' fun d =>
      forall_congr' fun h => ih d (dec _ _ _ _ t h) _

/-- Each Boolean says which side of the cut the endpoint occupies.
Left vertices are observations and left facilities. Right vertices are
guards and right facilities. True is the source side. -/
def Closed {L R : Type} (edge : L → R → Prop) (usesL : L → L → Prop)
    (usesR : R → R → Prop) (l : L → Bool) (r : R → Bool) :=
  (∀ i j, edge i j → l i = false ∨ r j = true) ∧
  (∀ i f, usesL i f → l i = false → l f = false) ∧
  (∀ j f, usesR j f → r j = true → r f = true)

def Crosses {L R : Type} (edge : L → R → Prop) (usesL : L → L → Prop)
    (usesR : R → R → Prop) (l : L → Bool) (r : R → Bool) :=
  (∃ i j, edge i j ∧ l i = true ∧ r j = false) ∨
  (∃ i f, usesL i f ∧ l f = true ∧ l i = false) ∨
  (∃ j f, usesR j f ∧ r j = true ∧ r f = false)

theorem closure {L R : Type} (e : L → R → Prop) (u : L → L → Prop) (v : R → R → Prop)
    (l : L → Bool) (r : R → Bool) :
    Closed e u v l r ↔ ¬ Crosses e u v l r := by
  unfold Closed Crosses
  push Not
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨fun i j h t => by simpa [t] using a _ _ h,
           fun i f h t a => by simpa [t] using b i f h a,
           fun j f h t => by simpa using c _ _ h t⟩
  · rintro ⟨a,b,c⟩
    refine ⟨fun i j h => ?_,fun i f h t => ?_,fun j f h t => ?_⟩
    · cases g : l i
      · exact .inl rfl
      · exact .inr (by simpa using a i j h g)
    · cases g : l f
      · rfl
      · simpa [t] using b i f h g
    · simpa using c j f h t

open scoped Classical in
theorem cut_price {L R : Type} (e : L → R → Prop) (u : L → L → Prop) (v : R → R → Prop)
    (finite penalty : (L → Bool) → (R → Bool) → ℝ) (M : ℝ)
    (pos : ∀ l r, 0 ≤ finite l r) (bound : ∀ l r, finite l r < M)
    (arc : ∀ l r, Crosses e u v l r → M ≤ penalty l r)
    (free : ∀ l r, ¬ Crosses e u v l r → penalty l r = 0)
    (b : ℝ) :
    (∃ l r, Closed e u v l r ∧ finite l r ≤ b) ↔
    (∃ l r, finite l r + penalty l r ≤ b) := by
  constructor
  · rintro ⟨l,r,h,c⟩
    exact ⟨l,r, by rw [free _ _ ((closure ..).mp h),add_zero]; exact c⟩
  · rintro ⟨l,r,c⟩
    by_cases q : Crosses e u v l r
    · refine ⟨fun _ => false,fun _ => true, by simp [Closed],?_⟩
      exact (bound _ _).le.trans (by linarith [pos l r,arc l r q])
    · exact ⟨l,r,(closure ..).mpr q,by rwa [free _ _ q,add_zero] at c⟩

def workers (p : Bool × Bool × Bool) :=
  (if p.1 then 1 else 2) + (if p.2.1 then 1 else 2) + (if p.2.2 then 1 else 2)
def price (p : Bool × Bool × Bool) :=
  (if p.1 then 5 else 2) + (if p.2.1 then 1 else 3) + (if p.2.2 then 8 else 4)
def optimum (n c : ℕ) :=
  (∃ p, workers p ≤ n ∧ price p = c) ∧ ∀ p, workers p ≤ n → c ≤ price p
theorem staffing : optimum 3 14 ∧ optimum 4 10 ∧ optimum 5 7 ∧ optimum 6 7 ∧
    (∀ p, 2 < workers p) := by unfold optimum; decide

theorem protect :
    (∀ a b : Bool, (a && b) = false → (if a then b else a) = false) ∧
    (∀ a b : Bool, (a = false → b = true) → (b = false → a = true) → a = true ∨ b = true) ∧
    (1/4 : ℚ) + 1 = (2:ℚ)*(1-3/8) := by
  refine ⟨by decide,by decide,by norm_num⟩
end VolumeII.Decision
