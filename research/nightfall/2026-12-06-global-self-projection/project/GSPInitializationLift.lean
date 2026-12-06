import GSPProductKernel
import GSPExamples

namespace Nightfall.GSP.RandomInitialization

open scoped BigOperators
variable {P : Type} [Fintype P] [DecidableEq P]
abbrev Original (P : Type) := Sum P Unit
abbrev Reduced := Fin 3

def originalOut : Original P → Bool
  | .inl _ => false
  | .inr _ => true

def reducedOut (z : Reduced) : Bool := decide (z=2)
def reducedNext (z : Reduced) : Reduced := if z=0 then 0 else 2

def originalKernel (p0 : P) (prob : P → ℝ) :
    Unit → Original P → Original P → ℝ
  | _, .inl p, .inl q => if q=p0 then 1-prob p else 0
  | _, .inl p, .inr _ => prob p
  | _, .inr _, .inl _ => 0
  | _, .inr _, .inr _ => 1

def reducedKernel : Unit → Reduced → Reduced → ℝ :=
  fun _ z z' => if z'=reducedNext z then 1 else 0

def init (prob : P → ℝ) : Original P → Reduced → ℝ
  | .inl p, z => if z=0 then 1-prob p else if z=1 then prob p else 0
  | .inr _, z => if z=2 then 1 else 0

theorem original_normalized (p0 : P) (prob : P → ℝ)
    (hp : ∀ p,0≤prob p ∧ prob p≤1) :
    (∀ x y,0≤originalKernel p0 prob () x y) ∧
    (∀ x,∑ y,originalKernel p0 prob () x y=1) := by
  constructor
  · intro x y
    cases x with
    | inl p =>
      cases y with
      | inl q => simp only [originalKernel]; split_ifs <;> linarith [(hp p).2]
      | inr q => exact (hp p).1
    | inr p => cases y <;> simp [originalKernel]
  · intro x
    cases x <;> rw [Fintype.sum_sum_type] <;> simp [originalKernel]

theorem init_normalized (prob : P → ℝ)
    (hp : ∀ p,0≤prob p ∧ prob p≤1) :
    (∀ x z,0 ≤ init prob x z) ∧ (∀ x,∑ z,init prob x z=1) := by
  constructor
  · intro x z
    cases x with
    | inl p => simp only [init]; split_ifs <;> linarith [(hp p).1,(hp p).2]
    | inr p => simp only [init]; split_ifs <;> norm_num
  · intro x
    cases x <;> simp [init,Fin.sum_univ_succ]

theorem original_word_formula (p0 : P) (prob : P → ℝ) (h0 : prob p0=0) :
    ∀ w final x,wordLaw (originalKernel p0 prob) originalOut w final x =
      ∑ z,init prob x z*wordLaw reducedKernel reducedOut w final z := by
  intro w
  induction w with
  | nil =>
    intro final x
    cases final <;> cases x <;>
      simp [wordLaw,originalOut,reducedOut,init,Fin.sum_univ_succ]
  | cons ya w ih =>
    rcases ya with ⟨y,a⟩
    cases a
    intro final x
    cases x with
    | inl p =>
      have hbase := ih final (Sum.inl p0)
      have hb := ih final (Sum.inr ())
      simp [init,h0,Fin.sum_univ_succ] at hbase hb
      cases y <;>
        simp [wordLaw,originalKernel,originalOut,reducedKernel,reducedNext,
          reducedOut,init,Fintype.sum_sum_type,Fin.sum_univ_succ,hbase,hb]
    | inr u =>
      cases u
      have hb := ih final (Sum.inr ())
      simp [init,Fin.sum_univ_succ] at hb
      cases y <;>
        simp [wordLaw,originalKernel,originalOut,reducedKernel,reducedNext,
          reducedOut,init,Fintype.sum_sum_type,Fin.sum_univ_succ,hb]

theorem original_next_one (p0 : P) (prob : P → ℝ) (p : P) :
    wordLaw (originalKernel p0 prob) originalOut [(false,())] true (Sum.inl p)=prob p := by
  simp [wordLaw,originalKernel,originalOut,Fintype.sum_sum_type]

theorem all_original_laws_distinct (p0 : P) (prob : P → ℝ)
    (hp : Function.Injective prob) :
    Function.Injective (fun x : Original P => fun w final =>
      wordLaw (originalKernel p0 prob) originalOut w final x) := by
  intro x y h
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      apply congrArg Sum.inl
      apply hp
      have he := congrFun (congrFun h [(false,())]) true
      simpa only [original_next_one] using he
    | inr u =>
      have he := congrFun (congrFun h []) true
      simp [wordLaw,originalOut] at he
  | inr u =>
    cases y with
    | inl q =>
      have he := congrFun (congrFun h []) true
      simp [wordLaw,originalOut] at he
    | inr v => cases u; cases v; rfl

/-- Any two distinct normalized mixtures supported in the zero-record
class force at least two states in that class. A one-record state
is also required, so three states are necessary. -/
theorem three_state_support_lower {Z : Type} [Fintype Z] [DecidableEq Z]
    (out : Z → Bool) (w v : Z → ℝ)
    (hw : ∀ z,0≤w z) (hv : ∀ z,0≤v z)
    (hw1 : ∑ z,w z=1) (hv1 : ∑ z,v z=1)
    (hzero : ∀ z,out z=true → w z=0 ∧ v z=0)
    (hne : w≠v) (hone : ∃ z,out z=true) :
    3≤Fintype.card Z := by
  classical
  let Z0 := Finset.univ.filter (fun z => out z=false)
  let Z1 := Finset.univ.filter (fun z => out z=true)
  have hZ1 : 0<Z1.card := by
    obtain ⟨z,hz⟩ := hone
    exact Finset.card_pos.mpr ⟨z,by simp [Z1,hz]⟩
  have hZ0 : 2≤Z0.card := by
    by_contra! hn
    have hpos : 0<Z0.card := by
      by_contra! hz
      have he : Z0=∅ := Finset.card_eq_zero.mp (by omega)
      have hall : ∀ z,w z=0 := by
        intro z
        cases h : out z
        · have hm : z∈Z0 := by simp [Z0,h]
          simp [he] at hm
        · exact (hzero z h).1
      simp [hall] at hw1
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show Z0.card=1 by omega)
    have ht : ∀ t≠z,out t=true := by
      intro t h
      cases he : out t
      · have hm : t∈Z0 := by simp [Z0,he]
        rw [hz] at hm
        exact (h (Finset.mem_singleton.mp hm)).elim
      · rfl
    have hW : w z=1 := by
      rw [←hw1]
      symm
      apply Finset.sum_eq_single z
      · intro t _ h
        exact (hzero t (ht t h)).1
      · simp
    have hV : v z=1 := by
      rw [←hv1]
      symm
      apply Finset.sum_eq_single z
      · intro t _ h
        exact (hzero t (ht t h)).2
      · simp
    apply hne
    funext t
    by_cases h : t=z
    · subst t; rw [hW,hV]
    · exact ((hzero t (ht t h)).1).trans ((hzero t (ht t h)).2).symm
  have hdis : Disjoint Z0 Z1 := by
    apply Finset.disjoint_left.mpr
    intro z h0 h1
    have ha := (Finset.mem_filter.mp h0).2
    have hb := (Finset.mem_filter.mp h1).2
    simp [ha] at hb
  have hun : Z0∪Z1=Finset.univ := by
    ext z
    cases he : out z <;> simp [Z0,Z1,he]
  have hh := Finset.card_union_of_disjoint hdis
  rw [hun,Finset.card_univ] at hh
  omega

theorem three_state_necessary {Z : Type} [Fintype Z] [DecidableEq Z]
    (p0 p1 : P) (prob : P → ℝ) (h0 : prob p0=0) (h1 : prob p1=1)
    (out : Z → Bool) (K : Unit → Z → Z → ℝ)
    (w : Original P → Z → ℝ)
    (hw : ∀ x z,0≤w x z) (hw1 : ∀ x,∑ z,w x z=1)
    (he : ∀ x word final,
      wordLaw (originalKernel p0 prob) originalOut word final x =
        ∑ z,w x z*wordLaw K out word final z) :
    3≤Fintype.card Z := by
  classical
  apply three_state_support_lower out (w (Sum.inl p0)) (w (Sum.inl p1))
    (hw _) (hw _) (hw1 _) (hw1 _)
  · intro z hz
    have support (p : P) : w (Sum.inl p) z=0 := by
      have h := he (Sum.inl p) [] true
      simp only [wordLaw,originalOut,Bool.false_eq_true,if_false,mul_ite,mul_one,mul_zero] at h
      have hl := Finset.single_le_sum
        (f := fun t => if out t=true then w (Sum.inl p) t else 0)
        (fun t _ => by split_ifs <;> simp [hw]) (Finset.mem_univ z)
      rw [←h,if_pos hz] at hl
      exact le_antisymm hl (hw _ _)
    exact ⟨support p0,support p1⟩
  · intro h
    have hA := he (Sum.inl p0) [(false,())] true
    have hB := he (Sum.inl p1) [(false,())] true
    rw [original_next_one,h0,h] at hA
    rw [original_next_one,h1] at hB
    linarith
  · by_contra! h
    have hh := he (Sum.inr ()) [] true
    simp [wordLaw,originalOut,h] at hh

noncomputable def parameters (m : ℕ) (i : Fin (m+3)) : ℝ := (i.val:ℝ)/(m+2)

theorem parameters_injective (m : ℕ) : Function.Injective (parameters m) := by
  intro i j h
  have hn : (m:ℝ)+2≠0 := by positivity
  unfold parameters at h
  have he := (div_left_inj' hn).mp h
  apply Fin.ext
  exact_mod_cast he

end Nightfall.GSP.RandomInitialization

namespace Nightfall.GSP.Lifted

open scoped BigOperators
variable {I J V : Type} [Fintype I] [Fintype J] [AddCommGroup V]

noncomputable def sumCoordinates : (Option J→V) ≃ V×(J→V) where
  toFun r := (r none+∑ j,r (some j),fun j => r (some j))
  invFun y
    | none => y.1-∑ j,y.2 j
    | some j => y.2 j
  left_inv r := by
    funext j
    cases j <;> simp
  right_inv y := by
    apply Prod.ext
    · simp
    · rfl

abbrev LiftState (I J V : Type) := (I→V)×(I→J→V)

def liftStep (A : (I→V)→(I→V)) (s : LiftState I J V) :
    LiftState I J V := (A s.1,fun i j => s.2 i j+s.1 i)

def liftInverse (Ainv : (I→V)→(I→V)) (s : LiftState I J V) :
    LiftState I J V := (Ainv s.1,fun i j => s.2 i j-(Ainv s.1) i)

theorem lift_left_inverse (A B : (I→V)→(I→V)) (h : Function.LeftInverse B A) :
    Function.LeftInverse (liftInverse (J:=J) B) (liftStep (J:=J) A) := by
  intro s
  apply Prod.ext
  · exact h s.1
  · funext i j
    simp [liftInverse,liftStep,h s.1]

theorem lift_right_inverse (A B : (I→V)→(I→V)) (h : Function.RightInverse B A) :
    Function.RightInverse (liftInverse (J:=J) B) (liftStep (J:=J) A) := by
  intro s
  apply Prod.ext
  · exact h s.1
  · funext i j
    simp [liftInverse,liftStep]

theorem lift_bijective (A : (I→V)→(I→V)) (h : Function.Bijective A) :
    Function.Bijective (liftStep (J:=J) A) := by
  classical
  let e := Equiv.ofBijective A h
  exact ⟨Function.LeftInverse.injective (lift_left_inverse A e.symm e.left_inv),
    Function.RightInverse.surjective (lift_right_inverse A e.symm e.right_inv)⟩

theorem lift_trace (A : (I→V)→(I→V)) (s : LiftState I J V) (t : ℕ) :
    (Examples.iterStep (liftStep A) s t).1=Examples.iterStep A s.1 t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [Examples.iterStep,liftStep,ih]

end Nightfall.GSP.Lifted
