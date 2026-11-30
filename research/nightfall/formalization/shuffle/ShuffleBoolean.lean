import ShuffleCore

set_option autoImplicit false
namespace Nightfall.Shuffle

def allN (n : Nat) (f : Nat → Bool) : Bool := (List.range n).all f
def anyN (n : Nat) (f : Nat → Bool) : Bool := (List.range n).any f

theorem allN_at {n : Nat} {f : Nat → Bool} (h : allN n f = true)
    {i : Nat} (hi : i < n) : f i = true := by
  unfold allN at h
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem anyN_witness {n : Nat} {f : Nat → Bool} (h : anyN n f = true) :
    ∃ i, i < n ∧ f i = true := by
  unfold anyN at h
  obtain ⟨i,hi,hf⟩ := List.any_eq_true.mp h
  exact ⟨i,List.mem_range.mp hi,hf⟩

structure RawCertificate where
  start : Nat
  order : Nat
  positions : List Nat

def rawPos (c : RawCertificate) (a i : Nat) : Nat :=
  c.positions[a*c.order+i]?.getD 0

def geometryCheck (n k : Nat) (c : RawCertificate) : Bool :=
  decide (2 ≤ c.order ∧ c.start + k*c.order ≤ n) &&
  (allN k (fun a => allN c.order (fun i =>
      decide (c.start ≤ rawPos c a i ∧ rawPos c a i < c.start + k*c.order))) &&
  (allN k (fun a => allN c.order (fun i => allN c.order (fun j =>
      if i < j then decide (rawPos c a i < rawPos c a j) else true))) &&
  (allN k (fun a => allN k (fun b => allN c.order (fun i => allN c.order (fun j =>
      if rawPos c a i = rawPos c b j then decide (a=b ∧ i=j) else true)))) &&
   allN (k*c.order) (fun q => anyN k (fun a => anyN c.order (fun i =>
      decide (rawPos c a i = c.start+q)))))))

/-- Every accepted raw geometric certificate determines an actual partition,
    independently of the code that generated the positions. -/
theorem geometryCheck_sound {n k : Nat} {c : RawCertificate}
    (h : geometryCheck n k c = true) :
    2 ≤ c.order ∧ ∃ p : Partition n k c.order,
      ∀ a i, (p.block a i).val = rawPos c a.val i.val := by
  unfold geometryCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hb,hpos,hord,hdis,hcov⟩ := h
  have hb' : 2 ≤ c.order ∧ c.start + k*c.order ≤ n := of_decide_eq_true hb
  have bounds : ∀ a i : Nat, a < k → i < c.order →
      c.start ≤ rawPos c a i ∧ rawPos c a i < c.start + k*c.order := by
    intro a i ha hi
    exact of_decide_eq_true (allN_at (allN_at hpos ha) hi)
  let b : Fin k → Fin c.order → Fin n := fun a i =>
    ⟨rawPos c a.val i.val,Nat.lt_of_lt_of_le (bounds _ _ a.isLt i.isLt).2 hb'.2⟩
  have ho : ∀ a i j, i.val < j.val → (b a i).val < (b a j).val := by
    intro a i j hij
    have h₀ := allN_at (allN_at (allN_at hord a.isLt) i.isLt) j.isLt
    rw [if_pos hij] at h₀
    exact of_decide_eq_true h₀
  have hd : ∀ a a' i j, b a i = b a' j → a = a' ∧ i = j := by
    intro a a' i j he
    have hv := congrArg (fun z : Fin n => z.val) he
    change rawPos c a.val i.val = rawPos c a'.val j.val at hv
    have h₀ := allN_at (allN_at (allN_at (allN_at hdis a.isLt) a'.isLt) i.isLt) j.isLt
    rw [if_pos hv] at h₀
    have hh : a.val=a'.val ∧ i.val=j.val := of_decide_eq_true h₀
    exact ⟨Fin.ext hh.1,Fin.ext hh.2⟩
  have hc : ∀ z : Fin n, (c.start ≤ z.val ∧ z.val < c.start+k*c.order) ↔
      ∃ a i, b a i = z := by
    intro z
    constructor
    · intro hz
      have hq : z.val-c.start < k*c.order := by omega
      obtain ⟨a,ha,h₁⟩ := anyN_witness (allN_at hcov hq)
      obtain ⟨i,hi,h₂⟩ := anyN_witness h₁
      have hh : rawPos c a i = c.start+(z.val-c.start) := of_decide_eq_true h₂
      refine ⟨⟨a,ha⟩,⟨i,hi⟩,Fin.ext ?_⟩
      change rawPos c a i = z.val
      omega
    · rintro ⟨a,i,he⟩
      have hh := bounds _ _ a.isLt i.isLt
      have hv := congrArg (fun z : Fin n => z.val) he
      change rawPos c a.val i.val = z.val at hv
      omega
  exact ⟨hb'.1,⟨c.start,b,hb'.2,ho,hd,hc⟩,fun _ _ => rfl⟩

def patternCheck (k : Nat) (c : RawCertificate) (rel : Nat → Nat → Bool) : Bool :=
  allN c.order (fun i => allN c.order (fun j =>
    if i < j then
      (allN k (fun a => rel (rawPos c a i) (rawPos c a j))) ||
      (allN k (fun a => rel (rawPos c a j) (rawPos c a i)))
    else true))

def rawCheck (n k : Nat) (c : RawCertificate) (rel : Nat → Nat → Bool) : Bool :=
  geometryCheck n k c && patternCheck k c rel

def BoolRelSound {n : Nat} (rel : Nat → Nat → Bool) (x : Word n) : Prop :=
  ∀ i j : Fin n, rel i.val j.val = true → x i < x j

/-- Executable exact-cover certificate checker, with no assumptions on the
    certificate generator or relation construction except verified soundness. -/
theorem rawCheck_sound {n k : Nat} {c : RawCertificate} {rel : Nat → Nat → Bool}
    {x : Word n} (hr : BoolRelSound rel x) (h : rawCheck n k c rel = true) :
    HasShuffle k x := by
  unfold rawCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨ht,p,hp⟩ := geometryCheck_sound h.1
  have direction : ∀ i j : Fin c.order, i.val < j.val →
      (∀ a, x (p.block a i) < x (p.block a j)) ∨
      (∀ a, x (p.block a j) < x (p.block a i)) := by
    intro i j hij
    have h₀ := allN_at (allN_at h.2 i.isLt) j.isLt
    rw [if_pos hij] at h₀
    simp only [Bool.or_eq_true] at h₀
    rcases h₀ with h₁ | h₁
    · left
      intro a
      apply hr
      rw [hp a i,hp a j]
      exact allN_at h₁ a.isLt
    · right
      intro a
      apply hr
      rw [hp a j,hp a i]
      exact allN_at h₁ a.isLt
  refine ⟨c.order,ht,p,?_⟩
  intro a b i j
  by_cases hij : i.val < j.val
  · rcases direction i j hij with hh | hh
    · exact ⟨fun _ => hh b,fun _ => hh a⟩
    · have ha : ¬ x (p.block a i) < x (p.block a j) := by have h := hh a; omega
      have hb : ¬ x (p.block b i) < x (p.block b j) := by have h := hh b; omega
      simp [ha,hb]
  · by_cases hji : j.val < i.val
    · rcases direction j i hji with hh | hh
      · have ha : ¬ x (p.block a i) < x (p.block a j) := by have h := hh a; omega
        have hb : ¬ x (p.block b i) < x (p.block b j) := by have h := hh b; omega
        simp [ha,hb]
      · exact ⟨fun _ => hh b,fun _ => hh a⟩
    · have he : i=j := Fin.ext (by omega)
      subst j
      simp

/-- A literal uses a pair of positions as its propositional variable.
    The external DIMACS encoding is not part of the trusted semantics. -/
structure Lit where
  i : Nat
  j : Nat
  positive : Bool
  deriving DecidableEq, Repr

abbrev Clause := List Lit
def Valuation := Nat → Nat → Bool

def negLit (l : Lit) : Lit := ⟨l.i,l.j,!l.positive⟩

def evalLit (v : Valuation) (l : Lit) : Bool :=
  if l.positive then v l.i l.j else !(v l.i l.j)

theorem eval_negLit (v : Valuation) (l : Lit) :
    evalLit v (negLit l) = !(evalLit v l) := by
  cases l with
  | mk i j p => cases p <;> simp [evalLit,negLit]

def ClauseSat (v : Valuation) (c : Clause) : Prop :=
  ∃ l : Lit, l ∈ c ∧ evalLit v l = true

def AllFalse (v : Valuation) (c : Clause) : Prop :=
  ∀ l : Lit, l ∈ c → evalLit v l = false

def AllSat (v : Valuation) : List Clause → Prop
  | [] => True
  | c::cs => ClauseSat v c ∧ AllSat v cs

theorem not_sat_allFalse {v : Valuation} {c : Clause} (h : ¬ ClauseSat v c) :
    AllFalse v c := by
  intro l hl
  cases he : evalLit v l
  · rfl
  · exact False.elim (h ⟨l,hl,he⟩)

def residual (known : Clause) (c : Clause) : Clause :=
  c.filter (fun l => !decide (l ∈ known))

theorem residual_sat {v : Valuation} {known c : Clause}
    (hk : AllFalse v known) (hc : ClauseSat v c) :
    ClauseSat v (residual known c) := by
  obtain ⟨l,hl,hv⟩ := hc
  have hn : l ∉ known := by
    intro hh
    have hf := hk l hh
    rw [hv] at hf
    contradiction
  exact ⟨l,List.mem_filter.mpr ⟨hl,by simp [hn]⟩,hv⟩

/-- Reverse unit propagation. A target clause is assumed false;
    each hint must be unit or contradictory under the accumulated assignment. -/
def rupRun (known : Clause) : List Clause → Bool
  | [] => false
  | c::cs =>
    match residual known c with
    | [] => true
    | [l] => rupRun (negLit l :: known) cs
    | _ => false

theorem rupRun_refutes {v : Valuation} (hints : List Clause) (known : Clause)
    (hknown : AllFalse v known) (hs : AllSat v hints)
    (hc : rupRun known hints = true) : False := by
  induction hints generalizing known with
  | nil => simp [rupRun] at hc
  | cons c cs ih =>
    have hv := residual_sat hknown hs.1
    cases he : residual known c with
    | nil =>
      obtain ⟨l,hl,_⟩ := hv
      simp [he] at hl
    | cons l ls =>
      cases ls with
      | nil =>
        obtain ⟨a,ha,ha'⟩ := hv
        have heq : a=l := by simpa [he] using ha
        subst a
        have hneg : evalLit v (negLit l) = false := by
          rw [eval_negLit,ha']
          rfl
        have hnew : AllFalse v (negLit l::known) := by
          intro a ha
          rcases List.mem_cons.mp ha with heq | ha
          · subst a
            exact hneg
          · exact hknown a ha
        exact ih (negLit l::known) hnew hs.2 (by simpa [rupRun,he] using hc)
      | cons a as => simp [rupRun,he] at hc

theorem rup_sound {v : Valuation} (target : Clause) (hints : List Clause)
    (hs : AllSat v hints) (h : rupRun target hints = true) : ClauseSat v target := by
  classical
  by_cases hc : ClauseSat v target
  · exact hc
  · exact False.elim (rupRun_refutes hints target (not_sat_allFalse hc) hs h)

def wordVal {n : Nat} (x : Word n) : Valuation := fun i j =>
  if hi : i < n then
    if hj : j < n then decide (x ⟨i,hi⟩ < x ⟨j,hj⟩) else false
  else false

def requiredLit (i j : Nat) : Lit :=
  if i < j then ⟨i,j,false⟩ else ⟨j,i,true⟩

def clauseRel (c : Clause) (i j : Nat) : Bool :=
  decide (i ≠ j) && decide (requiredLit i j ∈ c)

theorem clauseRel_sound {n : Nat} {x : Word n} (hx : InjectiveWord x)
    {c : Clause} (hc : AllFalse (wordVal x) c) : BoolRelSound (clauseRel c) x := by
  intro i j h
  unfold clauseRel at h
  simp only [Bool.and_eq_true] at h
  have hn : i.val ≠ j.val := of_decide_eq_true h.1
  have hm : requiredLit i.val j.val ∈ c := of_decide_eq_true h.2
  have hf := hc _ hm
  by_cases hij : i.val < j.val
  · simpa [requiredLit,hij,evalLit,wordVal,i.isLt,j.isLt] using hf
  · have hh : ¬ x j < x i := by
      simpa [requiredLit,hij,evalLit,wordVal,i.isLt,j.isLt] using hf
    have hne : x i ≠ x j := by
      intro he
      exact hn (congrArg (fun z : Fin n => z.val) (hx i j he))
    omega

/-- Each checked shuffle clause is necessary for avoidance. -/
theorem shuffle_clause_sound {n k : Nat} {x : Word n}
    (hx : InjectiveWord x) (avoid : ¬ HasShuffle k x) (c : Clause)
    (cert : RawCertificate) (h : rawCheck n k cert (clauseRel c) = true) :
    ClauseSat (wordVal x) c := by
  classical
  by_cases hs : ClauseSat (wordVal x) c
  · exact hs
  · exact False.elim (avoid (rawCheck_sound (clauseRel_sound hx (not_sat_allFalse hs)) h))

def triangleClause (i j l : Nat) (b : Bool) : Clause :=
  [⟨i,j,!b⟩,⟨j,l,!b⟩,⟨i,l,b⟩]

theorem triangle_clause_sound {n : Nat} (x : Word n) (i j l : Fin n) (b : Bool) :
    ClauseSat (wordVal x) (triangleClause i.val j.val l.val b) := by
  classical
  by_cases h : ClauseSat (wordVal x) (triangleClause i.val j.val l.val b)
  · exact h
  · have hf := not_sat_allFalse h
    have h₁ := hf ⟨i.val,j.val,!b⟩ (by simp [triangleClause])
    have h₂ := hf ⟨j.val,l.val,!b⟩ (by simp [triangleClause])
    have h₃ := hf ⟨i.val,l.val,b⟩ (by simp [triangleClause])
    cases b <;>
      simp [evalLit,wordVal,i.isLt,j.isLt,l.isLt] at h₁ h₂ h₃ <;> omega

theorem empty_clause_false {v : Valuation} (h : ClauseSat v []) : False := by
  obtain ⟨l,hl,_⟩ := h
  simp at hl

#print axioms geometryCheck_sound
#print axioms rawCheck_sound
#print axioms rup_sound
#print axioms clauseRel_sound
#print axioms shuffle_clause_sound
#print axioms triangle_clause_sound

end Nightfall.Shuffle
