import AdaptiveSpectralRestorationRepair
import AdaptiveSpectralRestorationCore

/-! Concrete source-oblivious adaptive query schedule, cylinder identity,
and binary tree compilation. The selector is an explicit argument here;
the final theorem must construct it from uniform influences. -/
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev History (ι : Type*) := Finset ι × Word ι

def recordRead (A : Finset ι) (x : Word ι) : Word ι :=
  fun i => if i ∈ A then x i else 0

theorem recordRead_eq_iff (A : Finset ι) (x y : Word ι) :
    recordRead A x = recordRead A y ↔ ∀ i ∈ A, x i=y i := by
  constructor
  · intro h i hi
    have he := congrFun h i
    simpa [recordRead,hi] using he
  · intro h
    ext i
    by_cases hi : i ∈ A <;> simp [recordRead,hi,h]

noncomputable def closeSet (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ)) (A : Finset ι) : Finset ι :=
  Classical.choose (clean_closure D d m hd hm c hc1 hc2 A)

theorem closeSet_spec (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ)) (A : Finset ι) :
    let B := closeSet D d m hd hm c hc1 hc2 A
    A ⊆ B ∧ Clean D B d m ∧
      (B.card:ℝ)-A.card ≤ c*((dualRank D B:ℝ)-dualRank D A) :=
  Classical.choose_spec (clean_closure D d m hd hm c hc1 hc2 A)

noncomputable def nextRead (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (chooseCoord : History ι → Option ι) (h : History ι) : Finset ι :=
  match chooseCoord h with
  | none => h.1
  | some i => closeSet D d m hd hm c hc1 hc2 (insert i h.1)

theorem nextRead_spec (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (chooseCoord : History ι → Option ι) (h : History ι)
    (hclean : Clean D h.1 d m) :
    let B := nextRead D d m hd hm c hc1 hc2 chooseCoord h
    h.1 ⊆ B ∧ Clean D B d m ∧
      (B.card:ℝ)-h.1.card ≤ 1+c*((dualRank D B:ℝ)-dualRank D h.1) := by
  classical
  have hc : 0 ≤ c := le_trans (by positivity : (0:ℝ) ≤ ((2*d-2:ℕ):ℝ)) hc1
  cases he : chooseCoord h with
  | none => simp [nextRead,he,hclean]
  | some i =>
    let A' := insert i h.1
    have hsub : h.1 ⊆ A' := Finset.subset_insert _ _
    have hr := dualRank_mono D hsub
    have hr' : (dualRank D h.1:ℝ) ≤ dualRank D A' := by exact_mod_cast hr
    have hcard : (A'.card:ℝ) ≤ (h.1.card:ℝ)+1 := by
      exact_mod_cast Finset.card_insert_le i h.1
    obtain ⟨hs,hcB,hcost⟩ := closeSet_spec D d m hd hm c hc1 hc2 A'
    simp only [nextRead,he]
    refine ⟨hsub.trans hs,hcB,?_⟩
    linarith [mul_le_mul_of_nonneg_left hr' hc]

/-- Fixed fuel schedule; a transition is determined only by the current
read set and its observed values. Each batch reads only new coordinates. -/
def runSchedule (next : History ι → Finset ι) (x : Word ι) : ℕ → History ι
  | 0 => (∅,0)
  | t+1 =>
    let A := next (runSchedule next x t)
    (A,recordRead A x)

theorem schedule_record (next : History ι → Finset ι) (x : Word ι) (t : ℕ) :
    (runSchedule next x t).2 = recordRead (runSchedule next x t).1 x := by
  cases t with
  | zero => ext i; simp [runSchedule,recordRead]
  | succ t => rfl

theorem schedule_cylinder (next : History ι → Finset ι)
    (hnext : ∀ h, h.1 ⊆ next h) (x y : Word ι) (t : ℕ) :
    runSchedule next y t = runSchedule next x t ↔
      ∀ i ∈ (runSchedule next x t).1, y i=x i := by
  constructor
  · intro h
    have he := congrArg Prod.snd h
    have hs := congrArg Prod.fst h
    rw [schedule_record,schedule_record,hs] at he
    exact (recordRead_eq_iff _ _ _).1 he
  · induction t with
    | zero => intro h; rfl
    | succ t ih =>
      intro h
      have hsub := hnext (runSchedule next x t)
      have hp : ∀ i ∈ (runSchedule next x t).1, y i=x i := by
        intro i hi
        exact h i (hsub hi)
      have hh := ih hp
      simp only [runSchedule,hh]
      congr 1
      exact (recordRead_eq_iff _ _ _).2 h

theorem schedule_rank_budget (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c rho : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (hslack : c*rho < 1)
    (hdensity : ∀ A : Finset ι, (dualRank D A:ℝ) ≤ rho*A.card)
    (chooseCoord : History ι → Option ι) (x : Word ι) (t : ℕ) :
    let next := nextRead D d m hd hm c hc1 hc2 chooseCoord
    let A := (runSchedule next x t).1
    Clean D A d m ∧ (A.card:ℝ) ≤ (t:ℝ)/(1-c*rho) := by
  classical
  let next := nextRead D d m hd hm c hc1 hc2 chooseCoord
  have hc : 0 ≤ c := le_trans (by positivity : (0:ℝ) ≤ ((2*d-2:ℕ):ℝ)) hc1
  have h : ∀ t, Clean D (runSchedule next x t).1 d m ∧
      ((runSchedule next x t).1.card:ℝ) ≤ (t:ℝ)+c*dualRank D (runSchedule next x t).1 := by
    intro t
    induction t with
    | zero =>
      simp only [runSchedule]
      refine ⟨clean_empty D d m hd hm c rho hc1 hc2 hslack hdensity,?_⟩
      simp [dualRank_empty]
    | succ t ih =>
      have hs := nextRead_spec D d m hd hm c hc1 hc2 chooseCoord
        (runSchedule next x t) ih.1
      dsimp [next] at hs
      simp only [runSchedule]
      refine ⟨hs.2.1,?_⟩
      push_cast
      linarith [ih.2,hs.2.2]
  refine ⟨(h t).1,?_⟩
  exact density_charge _ _ _ c rho hc (by linarith) (h t).2 (hdensity _)

/-- Actual binary original-coordinate tree. A node observes one field bit. -/
inductive QueryTree (ι : Type*) where
  | leaf (v : ℝ)
  | node (i : ι) (children : K → QueryTree ι)

namespace QueryTree
def eval : QueryTree ι → Word ι → ℝ
  | leaf v,_ => v
  | node i b,x => eval (b (x i)) x

def queries : QueryTree ι → Word ι → ℕ
  | leaf _,_ => 0
  | node i b,x => queries (b (x i)) x+1
end QueryTree

/-- Read a finite batch by ordinary bit-query nodes, accumulating answers. -/
def readList (h : Word ι) (cont : Word ι → QueryTree ι) :
    List ι → QueryTree ι
  | [] => cont h
  | i::is => .node i (fun b => readList (Function.update h i b) cont is)

def fillList (x : Word ι) (h : Word ι) : List ι → Word ι
  | [] => h
  | i::is => fillList x (Function.update h i (x i)) is

theorem readList_eval (x h : Word ι) (cont : Word ι → QueryTree ι) (l : List ι) :
    (readList h cont l).eval x = (cont (fillList x h l)).eval x := by
  induction l generalizing h with
  | nil => rfl
  | cons i is ih => exact ih _

theorem readList_queries (x h : Word ι) (cont : Word ι → QueryTree ι) (l : List ι) :
    (readList h cont l).queries x = l.length+(cont (fillList x h l)).queries x := by
  induction l generalizing h with
  | nil => simp [readList,fillList]
  | cons i is ih =>
    simp only [readList,QueryTree.queries,fillList,List.length_cons,ih]
    omega

theorem fillList_apply (x h : Word ι) (l : List ι) (i : ι) :
    fillList x h l i = if i ∈ l then x i else h i := by
  induction l generalizing h with
  | nil => simp [fillList]
  | cons j js ih =>
    rw [fillList,ih]
    by_cases hi : i ∈ js
    · simp [hi]
    · by_cases hij : i=j
      · subst j; simp [hi]
      · simp [hi,hij,Function.update_of_ne]

noncomputable def compileSchedule (next : History ι → Finset ι)
    (output : History ι → ℝ) : ℕ → History ι → QueryTree ι
  | 0,h => .leaf (output h)
  | t+1,h =>
    let B := next h
    readList h.2 (fun v => compileSchedule next output t (B,v)) (B\h.1).toList

theorem compile_one_fill (A B : Finset ι) (hAB : A ⊆ B) (x : Word ι) :
    fillList x (recordRead A x) (B\A).toList = recordRead B x := by
  ext i
  rw [fillList_apply]
  by_cases hi : i ∈ A <;> by_cases hb : i ∈ B
  · simp [recordRead,hi,hb]
  · exact False.elim (hb (hAB hi))
  · simp [recordRead,hi,hb]
  · simp [recordRead,hi,hb]

/-- The binary compilation exactly charges the difference in read-set
cardinality, without double-counting prior queries. -/
theorem batch_query_count (A B : Finset ι) (hAB : A ⊆ B) :
    (B\A).toList.length + A.card = B.card := by
  rw [Finset.length_toList,Finset.card_sdiff_of_subset hAB]
  have h := Finset.card_le_card hAB
  omega

#print axioms nextRead_spec
#print axioms schedule_cylinder
#print axioms schedule_rank_budget
#print axioms readList_eval
#print axioms readList_queries
#print axioms fillList_apply
#print axioms compile_one_fill
#print axioms batch_query_count

theorem nextRead_mono (D : Submodule K (Word ι)) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (c : ℝ)
    (hc1 : (2*d-2 : ℕ) ≤ c)
    (hc2 : (d*(m+1) : ℕ) ≤ c*(m:ℝ))
    (chooseCoord : History ι → Option ι) (h : History ι) :
    h.1 ⊆ nextRead D d m hd hm c hc1 hc2 chooseCoord h := by
  cases he : chooseCoord h with
  | none => simp [nextRead,he]
  | some i =>
    simp only [nextRead,he]
    exact (Finset.subset_insert _ _).trans
      (closeSet_spec D d m hd hm c hc1 hc2 (insert i h.1)).1

def advanceSchedule (next : History ι → Finset ι) (x : Word ι) :
    ℕ → History ι → History ι
  | 0,h => h
  | t+1,h =>
    let B := next h
    advanceSchedule next x t (B,recordRead B x)

theorem advance_last (next : History ι → Finset ι) (x : Word ι) (t : ℕ)
    (h : History ι) :
    advanceSchedule next x (t+1) h =
      let B := next (advanceSchedule next x t h)
      (B,recordRead B x) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [advanceSchedule]
    exact ih _

theorem advance_run (next : History ι → Finset ι) (x : Word ι) (t : ℕ) :
    advanceSchedule next x t (∅,0) = runSchedule next x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [advance_last,ih,runSchedule]

/-- Correctness of compilation for each actual input. It returns the
prediction of the final schedule state and charges every queried bit. -/
theorem compileSchedule_correct (next : History ι → Finset ι)
    (hnext : ∀ h, h.1 ⊆ next h) (output : History ι → ℝ) (x : Word ι)
    (t : ℕ) (A : Finset ι) :
    let h : History ι := (A,recordRead A x)
    (compileSchedule next output t h).eval x =
      output (advanceSchedule next x t h) ∧
    (compileSchedule next output t h).queries x+A.card =
      (advanceSchedule next x t h).1.card := by
  classical
  induction t generalizing A with
  | zero => simp [compileSchedule,advanceSchedule,QueryTree.eval,QueryTree.queries]
  | succ t ih =>
    let h : History ι := (A,recordRead A x)
    let B := next h
    have hab : A ⊆ B := hnext h
    have hfill := compile_one_fill A B hab x
    have hh := ih B
    have hc := batch_query_count A B hab
    change (readList (recordRead A x) (fun v => compileSchedule next output t (B,v))
      (B\A).toList).eval x = output (advanceSchedule next x t (B,recordRead B x)) ∧
      (readList (recordRead A x) (fun v => compileSchedule next output t (B,v))
      (B\A).toList).queries x+A.card =
        (advanceSchedule next x t (B,recordRead B x)).1.card
    rw [readList_eval,readList_queries,hfill]
    exact ⟨hh.1,by omega⟩

theorem compiled_schedule_terminal (next : History ι → Finset ι)
    (hnext : ∀ h, h.1 ⊆ next h) (output : History ι → ℝ) (x : Word ι) (t : ℕ) :
    (compileSchedule next output t (∅,0)).eval x = output (runSchedule next x t) ∧
    (compileSchedule next output t (∅,0)).queries x = (runSchedule next x t).1.card := by
  have h := compileSchedule_correct next hnext output x t ∅
  have hz : recordRead (∅ : Finset ι) x = 0 := by ext i; simp [recordRead]
  simp only [hz,Finset.card_empty,add_zero,advance_run] at h
  exact h

#print axioms nextRead_mono
#print axioms advance_last
#print axioms compileSchedule_correct
#print axioms compiled_schedule_terminal

end Nightfall.AdaptiveSpectralRestoration
