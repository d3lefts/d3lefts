import ShuffleCore

set_option autoImplicit false
namespace Nightfall.Shuffle

theorem closure_mono {n : Nat} {r s : Comparison n}
    (h : ∀ i j, r i j → s i j) {a b : Fin n}
    (hab : Closure r a b) : Closure s a b := by
  induction hab with
  | edge h₀ => exact Closure.edge (h _ _ h₀)
  | trans _ _ ih₁ ih₂ => exact Closure.trans ih₁ ih₂

theorem closure_add {n : Nat} (r : Comparison n) (a b : Fin n) :
    ∀ i j, Closure r i j → Closure (AddComparison r a b) i j :=
  fun _ _ h => closure_mono (fun _ _ h₀ => Or.inl h₀) h

theorem filter_length_le {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ a ∈ xs, p a = true → q a = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have htail : ∀ b ∈ xs, p b = true → q b = true := by
      intro b hb hp
      exact h b (List.mem_cons.mpr (Or.inr hb)) hp
    have hh := ih htail
    have ha := h a (List.mem_cons.mpr (Or.inl rfl))
    cases hp : p a <;> cases hq : q a <;>
      simp [List.filter, hp, hq] at * <;> omega

theorem filter_length_lt {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ a ∈ xs, p a = true → q a = true)
    (strict : ∃ a ∈ xs, p a = false ∧ q a = true) :
    (xs.filter p).length < (xs.filter q).length := by
  induction xs with
  | nil => simp at strict
  | cons a xs ih =>
    have htail : ∀ b ∈ xs, p b = true → q b = true := by
      intro b hb hp
      exact h b (List.mem_cons.mpr (Or.inr hb)) hp
    have hh := filter_length_le xs p q htail
    have ha := h a (List.mem_cons.mpr (Or.inl rfl))
    by_cases hstrict : p a = false ∧ q a = true
    · simp [List.filter, hstrict.1, hstrict.2]
      omega
    · have hst : ∃ b ∈ xs, p b = false ∧ q b = true := by
        obtain ⟨b, hb, hp, hq⟩ := strict
        rcases List.mem_cons.mp hb with hba | hbt
        · subst b
          exact False.elim (hstrict ⟨hp, hq⟩)
        · exact ⟨b, hbt, hp, hq⟩
      have hlt := ih htail hst
      cases hp : p a <;> cases hq : q a <;>
        simp [List.filter, hp, hq] at * <;> omega

noncomputable def predecessorRank {n : Nat} (r : Comparison n) (i : Fin n) : Nat := by
  classical
  exact ((List.ofFn (fun j : Fin n => j)).filter
    (fun j => decide (Closure r j i))).length

theorem predecessorRank_lt {n : Nat} {r : Comparison n}
    (acyclic : ∀ i, ¬ Closure r i i) {a b : Fin n}
    (hab : Closure r a b) : predecessorRank r a < predecessorRank r b := by
  classical
  unfold predecessorRank
  apply filter_length_lt
  · intro j hj hja
    exact decide_eq_true (Closure.trans (of_decide_eq_true hja) hab)
  · refine ⟨a, ?_, ?_, decide_eq_true hab⟩
    · simp
    · exact decide_eq_false (acyclic a)

noncomputable def linearRank {n : Nat} (r : Comparison n) : Word n :=
  fun i => predecessorRank r i * (n + 1) + i.val

theorem rank_order_lt {n : Nat} {r : Comparison n} {a b : Fin n}
    (h : predecessorRank r a < predecessorRank r b) :
    linearRank r a < linearRank r b := by
  unfold linearRank
  have hstep : predecessorRank r a + 1 ≤ predecessorRank r b := by omega
  have hm := Nat.mul_le_mul_right (n + 1) hstep
  rw [Nat.add_mul, Nat.one_mul] at hm
  have ha := a.isLt
  omega

theorem linearRank_injective {n : Nat} (r : Comparison n) :
    InjectiveWord (linearRank r) := by
  intro a b h
  by_cases hlt : predecessorRank r a < predecessorRank r b
  · have hh := rank_order_lt hlt
    omega
  · by_cases hgt : predecessorRank r b < predecessorRank r a
    · have hh := rank_order_lt hgt
      omega
    · have he : predecessorRank r a = predecessorRank r b := by omega
      unfold linearRank at h
      rw [he] at h
      exact Fin.ext (by omega)

theorem acyclic_realization {n : Nat} {r : Comparison n}
    (acyclic : ∀ i, ¬ Closure r i i) :
    ∃ x : Word n, InjectiveWord x ∧ Realizes r x := by
  refine ⟨linearRank r, linearRank_injective r, ?_⟩
  intro a b hab
  exact rank_order_lt (predecessorRank_lt acyclic (Closure.edge hab))

theorem realizable_iff_acyclic {n : Nat} (r : Comparison n) :
    (∃ x : Word n, InjectiveWord x ∧ Realizes r x) ↔
      ∀ i, ¬ Closure r i i := by
  constructor
  · rintro ⟨x, hx, hr⟩ i
    exact realized_acyclic hr i
  · exact acyclic_realization

def TotalClosure {n : Nat} (r : Comparison n) : Prop :=
  ∀ a b, a ≠ b → Closure r a b ∨ Closure r b a

theorem total_realization_forces_pattern {n k : Nat} {r : Comparison n}
    (hk : 0 < k) (total : TotalClosure r) (acyclic : ∀ i, ¬ Closure r i i)
    (force : Forces k n) : ClosedRoot k r := by
  obtain ⟨x, hx, hr⟩ := acyclic_realization acyclic
  obtain ⟨t, ht, p, hp⟩ := force x hx
  let zero : Fin k := ⟨0, hk⟩
  let pat : Fin t → Nat := fun i => x (p.block zero i)
  refine ⟨t, ht, p, pat, ?_, ?_⟩
  · intro i j hij
    exact (p.disjoint zero zero i j (hx _ _ hij)).2
  · intro a i j hij
    have hv : x (p.block a i) < x (p.block a j) :=
      (hp zero a i j).mp hij
    have hn : p.block a i ≠ p.block a j := by
      intro he
      rw [he] at hv
      omega
    rcases total _ _ hn with h | h
    · exact h
    · have hh := closure_sound hr _ _ h
      omega

/-- Depth-indexed refinement proof tree, including a verifiable cyclic leaf. -/
inductive ProofTree {n : Nat} (k : Nat) : Nat → Comparison n → Prop where
  | closed {r : Comparison n} : ClosedRoot k r → ProofTree k 0 r
  | cyclic {r : Comparison n} (i : Fin n) : Closure r i i → ProofTree k 0 r
  | split {r : Comparison n} {a b : Fin n} {d₁ d₂ : Nat} :
      a ≠ b → ProofTree k d₁ (AddComparison r a b) →
      ProofTree k d₂ (AddComparison r b a) → ProofTree k (max d₁ d₂ + 1) r

theorem proof_tree_sound {n k d : Nat} {r : Comparison n}
    (h : ProofTree k d r) (x : Word n) (hx : InjectiveWord x)
    (hr : Realizes r x) : HasShuffle k x := by
  induction h with
  | closed hc => exact closed_root_sound hc hr
  | cyclic i hi => exact False.elim (realized_acyclic hr i hi)
  | split hn _ _ ih₁ ih₂ =>
    rcases split_realization hn hx hr with h₁ | h₂
    · exact ih₁ h₁
    · exact ih₂ h₂

def CompleteOutside {n : Nat} (r : Comparison n)
    (todo : List (Fin n × Fin n)) : Prop :=
  ∀ a b, a ≠ b → (a,b) ∉ todo → (b,a) ∉ todo →
    Closure r a b ∨ Closure r b a

theorem complete_after_split {n : Nat} {r : Comparison n}
    {todo : List (Fin n × Fin n)} {a b : Fin n}
    (h : CompleteOutside r ((a,b)::todo)) :
    CompleteOutside (AddComparison r a b) todo := by
  intro i j hne hij hji
  by_cases h₁ : (i,j) = (a,b)
  · have hi : i = a := congrArg Prod.fst h₁
    have hj : j = b := congrArg Prod.snd h₁
    exact Or.inl (Closure.edge (Or.inr ⟨hi, hj⟩))
  · by_cases h₂ : (j,i) = (a,b)
    · have hj : j = a := congrArg Prod.fst h₂
      have hi : i = b := congrArg Prod.snd h₂
      exact Or.inr (Closure.edge (Or.inr ⟨hj, hi⟩))
    · have h₃ : (i,j) ∉ (a,b)::todo := by
        intro hm
        rcases List.mem_cons.mp hm with he | hm
        · exact h₁ he
        · exact hij hm
      have h₄ : (j,i) ∉ (a,b)::todo := by
        intro hm
        rcases List.mem_cons.mp hm with he | hm
        · exact h₂ he
        · exact hji hm
      rcases h i j hne h₃ h₄ with hc | hc
      · exact Or.inl (closure_add r a b _ _ hc)
      · exact Or.inr (closure_add r a b _ _ hc)

theorem complete_after_reverse_split {n : Nat} {r : Comparison n}
    {todo : List (Fin n × Fin n)} {a b : Fin n}
    (h : CompleteOutside r ((a,b)::todo)) :
    CompleteOutside (AddComparison r b a) todo := by
  apply complete_after_split
  intro i j hn hij hji
  apply h i j hn
  · intro hm
    rcases List.mem_cons.mp hm with he | hm
    · have he' : (j,i) = (b,a) := by
        exact congrArg Prod.swap he
      exact hji (List.mem_cons.mpr (Or.inl he'))
    · exact hij (List.mem_cons.mpr (Or.inr hm))
  · intro hm
    rcases List.mem_cons.mp hm with he | hm
    · have he' : (i,j) = (b,a) := by
        exact congrArg Prod.swap he
      exact hij (List.mem_cons.mpr (Or.inl he'))
    · exact hji (List.mem_cons.mpr (Or.inr hm))

/-- Theorem 3.4, abstract finite completeness: a list containing every
    unresolved unordered comparison suffices, with branch depth at most its length. -/
theorem finite_refinement_complete {n k : Nat} (hk : 0 < k)
    (force : Forces k n) (todo : List (Fin n × Fin n)) (r : Comparison n)
    (outside : CompleteOutside r todo) :
    ∃ d, d ≤ todo.length ∧ ProofTree k d r := by
  classical
  induction todo generalizing r with
  | nil =>
    by_cases hc : ∃ i, Closure r i i
    · obtain ⟨i, hi⟩ := hc
      exact ⟨0, by simp, ProofTree.cyclic i hi⟩
    · have hacyc : ∀ i, ¬ Closure r i i := fun i hi => hc ⟨i, hi⟩
      have ht : TotalClosure r := by
        intro a b hn
        exact outside a b hn (by simp) (by simp)
      exact ⟨0, by simp, ProofTree.closed (total_realization_forces_pattern hk ht hacyc force)⟩
  | cons ab todo ih =>
    obtain ⟨a,b⟩ := ab
    by_cases he : a = b
    · have ho : CompleteOutside r todo := by
        intro i j hn hi hj
        apply outside i j hn
        · intro hm
          rcases List.mem_cons.mp hm with hh | hh
          · have h₁ : i = a := congrArg Prod.fst hh
            have h₂ : j = b := congrArg Prod.snd hh
            exact hn (h₁.trans (he.trans h₂.symm))
          · exact hi hh
        · intro hm
          rcases List.mem_cons.mp hm with hh | hh
          · have h₁ : j = a := congrArg Prod.fst hh
            have h₂ : i = b := congrArg Prod.snd hh
            exact hn (h₂.trans (he.symm.trans h₁.symm))
          · exact hj hh
      obtain ⟨d, hd, hp⟩ := ih r ho
      exact ⟨d, by simp; omega, hp⟩
    · obtain ⟨d₁,h₁,p₁⟩ := ih (AddComparison r a b) (complete_after_split outside)
      obtain ⟨d₂,h₂,p₂⟩ := ih (AddComparison r b a) (complete_after_reverse_split outside)
      refine ⟨max d₁ d₂ + 1, ?_, ProofTree.split he p₁ p₂⟩
      simp
      omega

def prefixEmbedding {n m : Nat} (h : n ≤ m) (i : Fin n) : Fin m :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩

theorem lift_partition {n m k t : Nat} (h : n ≤ m)
    (p : Partition n k t) :
    ∃ q : Partition m k t, ∀ a i, q.block a i = prefixEmbedding h (p.block a i) := by
  let b : Fin k → Fin t → Fin m := fun a i => prefixEmbedding h (p.block a i)
  have hf : p.start + k*t ≤ m := Nat.le_trans p.fits h
  have ho : ∀ a i j, i.val < j.val → (b a i).val < (b a j).val :=
    fun a i j hh => p.ordered a i j hh
  have hd : ∀ a c i j, b a i = b c j → a = c ∧ i = j := by
    intro a c i j hh
    have hv := congrArg (fun z : Fin m => z.val) hh
    exact p.disjoint a c i j (Fin.ext hv)
  have hc : ∀ z : Fin m, (p.start ≤ z.val ∧ z.val < p.start + k*t) ↔
      ∃ a i, b a i = z := by
    intro z
    constructor
    · intro hz
      have hz' : z.val < n := Nat.lt_of_lt_of_le hz.2 p.fits
      let z' : Fin n := ⟨z.val,hz'⟩
      obtain ⟨a,i,hi⟩ := (p.covers z').mp hz
      have hv := congrArg (fun z : Fin n => z.val) hi
      exact ⟨a,i,Fin.ext hv⟩
    · rintro ⟨a,i,hi⟩
      have hh := (p.covers (p.block a i)).mpr ⟨a,i,rfl⟩
      have hv : (p.block a i).val = z.val := congrArg Fin.val hi
      omega
  exact ⟨⟨p.start,b,hf,ho,hd,hc⟩,fun _ _ => rfl⟩

theorem forces_monotone {k n m : Nat} (h : n ≤ m) (force : Forces k n) :
    Forces k m := by
  intro x hx
  let y : Word n := fun i => x (prefixEmbedding h i)
  have hy : InjectiveWord y := by
    intro i j he
    have hv := congrArg (fun z : Fin m => z.val) (hx _ _ he)
    exact Fin.ext hv
  obtain ⟨t,ht,p,hp⟩ := force y hy
  obtain ⟨q,hq⟩ := lift_partition h p
  refine ⟨t,ht,q,?_⟩
  intro a b i j
  rw [hq a i,hq a j,hq b i,hq b j]
  exact hp a b i j

/-- Terminal exact-threshold bridge. A forcing proof at n and a genuine
    avoiding word at n-1 establish minimality at every smaller length. -/
def ExactThreshold (k n : Nat) : Prop :=
  Forces k n ∧ ∀ m, m < n → ¬ Forces k m

theorem exact_from_adjacent {k n : Nat} (hn : 0 < n)
    (upper : Forces k n) (lower : ¬ Forces k (n-1)) :
    ExactThreshold k n := by
  refine ⟨upper,?_⟩
  intro m hm hf
  exact lower (forces_monotone (by omega : m ≤ n-1) hf)

#print axioms realizable_iff_acyclic
#print axioms total_realization_forces_pattern
#print axioms proof_tree_sound
#print axioms finite_refinement_complete
#print axioms forces_monotone
#print axioms exact_from_adjacent
end Nightfall.Shuffle
