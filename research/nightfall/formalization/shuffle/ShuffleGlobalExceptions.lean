import ShuffleExceptions
import ShuffleWindows

set_option autoImplicit false
namespace Nightfall.Shuffle

def localRel {n : Nat} (w : Nat) (x : Word n) (a b : Nat) : Bool :=
  decide (a < b+w ∧ b < a+w) && wordVal x a b

def DirectComparison {n : Nat} (w : Nat) (x : Word n) : Comparison n :=
  fun a b => a.val < b.val+w ∧ b.val < a.val+w ∧ x a < x b

theorem localRel_correct {n w : Nat} {x : Word n} (a b : Fin n) :
    localRel w x a.val b.val=true ↔ DirectComparison w x a b := by
  simp [localRel,DirectComparison,wordVal,a.isLt,b.isLt, and_assoc]

def DirectTriple {n : Nat} (k w : Nat) (x : Word n) : Prop :=
  ∃ cert : RawCertificate, cert.order=3 ∧ rawCheck n k cert (localRel w x)=true

def localClauseCheck (n w : Nat) (c : Clause) : Bool :=
  c.all (fun l => decide (l.i<l.j ∧ l.j<n ∧ l.j<l.i+w))

theorem localClauseRel {n w : Nat} {x : Word n} {c : Clause}
    (hx : InjectiveWord x) (hf : AllFalse (wordVal x) c)
    (hc : localClauseCheck n w c=true) :
    ∀ a b, clauseRel c a b=true → localRel w x a b=true := by
  intro a b h
  have hh := h
  simp only [clauseRel,Bool.and_eq_true] at hh
  have hne : a≠b := of_decide_eq_true hh.1
  have hm : requiredLit a b ∈ c := of_decide_eq_true hh.2
  have hbnd : (requiredLit a b).i < (requiredLit a b).j ∧
      (requiredLit a b).j<n ∧ (requiredLit a b).j < (requiredLit a b).i+w :=
    of_decide_eq_true (List.all_eq_true.mp hc _ hm)
  have hbounds : a<n ∧ b<n ∧ a<b+w ∧ b<a+w := by
    by_cases hab : a<b
    · simp [requiredLit,hab] at hbnd
      omega
    · simp [requiredLit,hab] at hbnd
      omega
  obtain ⟨ha,hb,hab,hba⟩ := hbounds
  have hv := clauseRel_sound hx hf (⟨a,ha⟩ : Fin n) (⟨b,hb⟩ : Fin n) h
  simp [localRel,wordVal,ha,hb,hab,hba,hv]

theorem rawCheck_mono {n k : Nat} {c : RawCertificate}
    {r q : Nat → Nat → Bool} (h : rawCheck n k c r=true)
    (imp : ∀ a b, r a b=true → q a b=true) :
    rawCheck n k c q=true := by
  simp only [rawCheck,Bool.and_eq_true] at h ⊢
  refine ⟨h.1,?_⟩
  unfold patternCheck
  apply allN_intro
  intro i hi
  apply allN_intro
  intro j hj
  by_cases hij : i<j
  · have hh := allN_at (allN_at h.2 hi) hj
    rw [if_pos hij] at hh ⊢
    simp only [Bool.or_eq_true] at hh ⊢
    rcases hh with h₁ | h₂
    · left
      apply allN_intro
      intro a ha
      exact imp _ _ (allN_at h₁ ha)
    · right
      apply allN_intro
      intro a ha
      exact imp _ _ (allN_at h₂ ha)
  · simp [hij]

theorem directTriple_clause_sound {n k w : Nat} {x : Word n}
    (hx : InjectiveWord x) (avoid : ¬ DirectTriple k w x)
    (c : Clause) (cert : RawCertificate) (ht : cert.order=3)
    (hl : localClauseCheck n w c=true)
    (hc : rawCheck n k cert (clauseRel c)=true) :
    ClauseSat (wordVal x) c := by
  classical
  by_cases hs : ClauseSat (wordVal x) c
  · exact hs
  · exact False.elim (avoid ⟨cert,ht,rawCheck_mono hc
      (localClauseRel hx (not_sat_allFalse hs) hl)⟩)

/-- A successful local triple checker produces a genuine partition forced by
    the comparisons present in its overlapping windows. -/
theorem directTriple_forced {n k w : Nat} {x : Word n}
    (hk : 0<k) (hx : InjectiveWord x) (h : DirectTriple k w x) :
    ∃ p : Partition n k 3, ∃ pat : Fin 3 → Nat,
      (∀ i j, pat i=pat j → i=j) ∧ ForcedPattern (DirectComparison w x) p pat := by
  obtain ⟨⟨s,t,ps⟩,ht,hc⟩ := h
  change t=3 at ht
  subst t
  let c : RawCertificate := ⟨s,3,ps⟩
  change rawCheck n k c (localRel w x)=true at hc
  simp only [rawCheck,Bool.and_eq_true] at hc
  obtain ⟨_,p,hp⟩ := geometryCheck_sound hc.1
  have direction : ∀ i j : Fin 3, i.val<j.val →
      (∀ a, DirectComparison w x (p.block a i) (p.block a j)) ∨
      (∀ a, DirectComparison w x (p.block a j) (p.block a i)) := by
    intro i j hij
    have h₀ := allN_at (allN_at hc.2 i.isLt) j.isLt
    rw [if_pos hij] at h₀
    simp only [Bool.or_eq_true] at h₀
    rcases h₀ with h₁ | h₁
    · left
      intro a
      apply (localRel_correct _ _).mp
      rw [hp a i,hp a j]
      exact allN_at h₁ a.isLt
    · right
      intro a
      apply (localRel_correct _ _).mp
      rw [hp a j,hp a i]
      exact allN_at h₁ a.isLt
  let zero : Fin k := ⟨0,hk⟩
  let pat : Fin 3 → Nat := fun i => x (p.block zero i)
  refine ⟨p,pat,?_,?_⟩
  · intro i j he
    exact (p.disjoint zero zero i j (hx _ _ he)).2
  · intro a i j hv
    change x (p.block zero i) < x (p.block zero j) at hv
    by_cases hij : i.val<j.val
    · rcases direction i j hij with hd | hd
      · exact hd a
      · have hh := (hd zero).2.2
        omega
    · have hne : i.val≠j.val := by
        intro he
        have he' : i=j := Fin.ext he
        subst j
        omega
      have hji : j.val<i.val := by omega
      rcases direction j i hji with hd | hd
      · have hh := (hd zero).2.2
        omega
      · exact hd a

/-- One clause is false exactly when all its local comparisons agree with
    the specified window system.  The forward direction is sufficient for
    the global exhaustion theorem. -/
def rootBlocker (n w : Nat) (ws : List (List Nat)) : Clause :=
  (List.range n).flatMap (fun i =>
    ((List.range n).filter (fun j => decide (i<j ∧ j<i+w))).map
      (fun j => ⟨i,j,!(directWindows w ws i j)⟩))

theorem rootBlocker_matches {n w : Nat} {x : Word n} {ws : List (List Nat)}
    (h : AllFalse (wordVal x) (rootBlocker n w ws)) :
    ∀ i j : Nat, i<j → j<n → j<i+w →
      wordVal x i j = directWindows w ws i j := by
  intro i j hij hj hlocal
  let l : Lit := ⟨i,j,!(directWindows w ws i j)⟩
  have hi : i<n := by omega
  have hm : l ∈ rootBlocker n w ws := by
    unfold rootBlocker
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_range.mpr hi,?_⟩
    apply List.mem_map.mpr
    exact ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,by simp [hij,hlocal]⟩,rfl⟩
  have hf := h l hm
  cases hd : directWindows w ws i j <;> cases hv : wordVal x i j <;>
    simp_all [l,evalLit]

#print axioms directTriple_clause_sound
#print axioms directTriple_forced
#print axioms rootBlocker_matches
end Nightfall.Shuffle
