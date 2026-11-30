import ShuffleWindows

set_option autoImplicit false
namespace Nightfall.Shuffle

def ReachEq {n : Nat} (r : Comparison n) (a b : Fin n) : Prop :=
  a = b ∨ Closure r a b

theorem reachEq_trans {n : Nat} {r : Comparison n} {a b c : Fin n}
    (h : ReachEq r a b) (g : ReachEq r b c) : ReachEq r a c := by
  rcases h with h | h
  · subst b; exact g
  · rcases g with g | g
    · subst c; exact Or.inr h
    · exact Or.inr (Closure.trans h g)

theorem closure_one_new_edge {n : Nat} {r : Comparison n} {a b i j : Fin n}
    (hback : ¬ ReachEq r b a)
    (h : Closure (AddComparison r a b) i j) :
    Closure r i j ∨ (ReachEq r i a ∧ ReachEq r b j) := by
  induction h with
  | edge h =>
    rcases h with h | ⟨h₁,h₂⟩
    · exact Or.inl (Closure.edge h)
    · exact Or.inr ⟨Or.inl h₁,Or.inl h₂.symm⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with h₁ | ⟨h₁,h₂⟩ <;> rcases ih₂ with g₁ | ⟨g₁,g₂⟩
    · exact Or.inl (Closure.trans h₁ g₁)
    · exact Or.inr ⟨reachEq_trans (Or.inr h₁) g₁,g₂⟩
    · exact Or.inr ⟨h₁,reachEq_trans h₂ (Or.inr g₁)⟩
    · exact False.elim (hback (reachEq_trans h₂ g₁))

theorem incomparable_add_acyclic {n : Nat} {r : Comparison n} {a b : Fin n}
    (acyc : ∀ i, ¬ Closure r i i) (hne : a ≠ b)
    (hback : ¬ Closure r b a) :
    ∀ i, ¬ Closure (AddComparison r a b) i i := by
  have hb : ¬ ReachEq r b a := by
    rintro (h | h)
    · exact hne h.symm
    · exact hback h
  intro i h
  rcases closure_one_new_edge hb h with h | ⟨h₁,h₂⟩
  · exact acyc i h
  · exact hb (reachEq_trans h₂ h₁)

def LongClosedRoot {n : Nat} (k : Nat) (r : Comparison n) : Prop :=
  ∃ t, 3 ≤ t ∧ ∃ p : Partition n k t, ∃ pat : Fin t → Nat,
    (∀ i j, pat i = pat j → i = j) ∧ ForcedPattern (Closure r) p pat

def LongRootForce {n : Nat} (k : Nat) (r : Comparison n) : Prop :=
  ∀ x : Word n, InjectiveWord x → Realizes r x →
    ∃ t, 3 ≤ t ∧ ShuffleOfOrder k t x

def RootPairAvoid {n : Nat} (k : Nat) (r : Comparison n) : Prop :=
  ∀ x : Word n, InjectiveWord x → Realizes r x → ¬ ShuffleOfOrder k 2 x

theorem total_long_root {n k : Nat} {r : Comparison n}
    (hk : 0 < k) (total : TotalClosure r) (acyclic : ∀ i, ¬ Closure r i i)
    (force : LongRootForce k r) : LongClosedRoot k r := by
  obtain ⟨x,hx,hr⟩ := acyclic_realization acyclic
  obtain ⟨t,ht,p,hp⟩ := force x hx hr
  let zero : Fin k := ⟨0,hk⟩
  let pat : Fin t → Nat := fun i => x (p.block zero i)
  refine ⟨t,ht,p,pat,?_,?_⟩
  · intro i j h
    exact (p.disjoint zero zero i j (hx _ _ h)).2
  · intro a i j hij
    have hv : x (p.block a i) < x (p.block a j) := (hp zero a i j).mp hij
    have hn : p.block a i ≠ p.block a j := by
      intro h; rw [h] at hv; omega
    rcases total _ _ hn with h | h
    · exact h
    · have hh := closure_sound hr _ _ h
      omega

inductive LongTree {n : Nat} (k : Nat) : Nat → Comparison n → Prop where
  | closed {r : Comparison n} : LongClosedRoot k r → LongTree k 0 r
  | split {r : Comparison n} {a b : Fin n} {d₁ d₂ : Nat} :
      a ≠ b → ¬ Closure r a b → ¬ Closure r b a →
      LongTree k d₁ (AddComparison r a b) →
      LongTree k d₂ (AddComparison r b a) → LongTree k (max d₁ d₂ + 1) r

theorem long_tree_sound {n k d : Nat} {r : Comparison n}
    (h : LongTree k d r) : LongRootForce k r := by
  induction h with
  | closed hc =>
    intro x hx hr
    obtain ⟨t,ht,p,pat,hi,hf⟩ := hc
    exact ⟨t,ht,transitive_certificate_sound hi hr hf⟩
  | split hn _ _ _ _ ih₁ ih₂ =>
    intro x hx hr
    rcases split_realization hn hx hr with h₁ | h₂
    · exact ih₁ x hx h₁
    · exact ih₂ x hx h₂

theorem complete_after_known {n : Nat} {r : Comparison n}
    {todo : List (Fin n × Fin n)} {a b : Fin n}
    (outside : CompleteOutside r ((a,b)::todo))
    (known : a=b ∨ Closure r a b ∨ Closure r b a) :
    CompleteOutside r todo := by
  intro i j hne hi hj
  by_cases h₁ : (i,j)=(a,b)
  · have ha : i=a := congrArg Prod.fst h₁
    have hb : j=b := congrArg Prod.snd h₁
    subst i; subst j
    rcases known with h | h
    · exact False.elim (hne h)
    · exact h
  · by_cases h₂ : (j,i)=(a,b)
    · have ha : j=a := congrArg Prod.fst h₂
      have hb : i=b := congrArg Prod.snd h₂
      subst i; subst j
      rcases known with h | h
      · exact False.elim (hne h.symm)
      · exact h.symm
    · apply outside i j hne
      · intro h; rcases List.mem_cons.mp h with h | h
        · exact h₁ h
        · exact hi h
      · intro h; rcases List.mem_cons.mp h with h | h
        · exact h₂ h
        · exact hj h

theorem long_force_add {n k : Nat} {r : Comparison n} (a b : Fin n)
    (hf : LongRootForce k r) : LongRootForce k (AddComparison r a b) := by
  intro x hx hr
  exact hf x hx (fun i j h => hr i j (Or.inl h))

theorem long_refinement_complete {n k : Nat} (hk : 0<k)
    (todo : List (Fin n × Fin n)) (r : Comparison n)
    (acyc : ∀ i, ¬ Closure r i i) (outside : CompleteOutside r todo)
    (hf : LongRootForce k r) :
    ∃ d, d≤todo.length ∧ LongTree k d r := by
  classical
  induction todo generalizing r with
  | nil =>
    have ht : TotalClosure r := fun a b hn => outside a b hn (by simp) (by simp)
    exact ⟨0,by simp,LongTree.closed (total_long_root hk ht acyc hf)⟩
  | cons ab todo ih =>
    obtain ⟨a,b⟩ := ab
    by_cases hknown : a=b ∨ Closure r a b ∨ Closure r b a
    · obtain ⟨d,hd,ht⟩ := ih r acyc (complete_after_known outside hknown) hf
      exact ⟨d,by simp; omega,ht⟩
    · have hne : a≠b := fun h => hknown (Or.inl h)
      have h₁ : ¬ Closure r a b := fun h => hknown (Or.inr (Or.inl h))
      have h₂ : ¬ Closure r b a := fun h => hknown (Or.inr (Or.inr h))
      obtain ⟨d₁,hd₁,ht₁⟩ := ih (AddComparison r a b)
        (incomparable_add_acyclic acyc hne h₂) (complete_after_split outside)
        (long_force_add a b hf)
      obtain ⟨d₂,hd₂,ht₂⟩ := ih (AddComparison r b a)
        (incomparable_add_acyclic acyc (Ne.symm hne) h₁) (complete_after_reverse_split outside)
        (long_force_add b a hf)
      refine ⟨max d₁ d₂+1,?_,LongTree.split hne h₁ h₂ ht₁ ht₂⟩
      simp; omega

theorem local_distant_complete {n w : Nat} (r : Comparison n)
    (hlocal : ∀ a b : Fin n, a.val < b.val → b.val<a.val+w →
      Closure r a b ∨ Closure r b a) :
    CompleteOutside r (distantPairs n w) := by
  intro a b hne ha hb
  by_cases hlt : a.val<b.val
  · by_cases hclose : b.val<a.val+w
    · exact hlocal a b hlt hclose
    · exact False.elim (ha (distantPairs_mem a b (by omega)))
  · have hne' : a.val≠b.val := fun h => hne (Fin.ext h)
    have hgt : b.val<a.val := by omega
    by_cases hclose : a.val<b.val+w
    · exact (hlocal b a hgt hclose).symm
    · exact False.elim (hb (distantPairs_mem b a (by omega)))

/-- Exact manuscript refinement system: no cyclic leaves, splits only at
    incomparable pairs, and every closing pattern has order at least three. -/
theorem long_window_refinement {n k w : Nat} (hk : 0<k)
    (r : Comparison n) (acyc : ∀ i, ¬ Closure r i i)
    (hlocal : ∀ a b : Fin n, a.val < b.val → b.val<a.val+w →
      Closure r a b ∨ Closure r b a)
    (avoid : RootPairAvoid k r) (force : Forces k n) :
    ∃ d, 2*d≤(n-w)*(n-w+1) ∧ LongTree k d r := by
  have hf : LongRootForce k r := by
    intro x hx hr
    obtain ⟨t,ht,hs⟩ := force x hx
    have hne : t≠2 := by
      intro h; subst t
      exact avoid x hx hr hs
    exact ⟨t,by omega,hs⟩
  obtain ⟨d,hd,ht⟩ := long_refinement_complete hk (distantPairs n w) r acyc
    (local_distant_complete r hlocal) hf
  have hh := distantPairs_bound n w
  exact ⟨d,by omega,ht⟩

theorem exact_long_refinement_equivalence {n k w : Nat} (hk : 0<k)
    (roots : List (Comparison n))
    (cover : ∀ x : Word n, InjectiveWord x →
      ShuffleOfOrder k 2 x ∨ ∃ r ∈ roots, Realizes r x)
    (acyc : ∀ r ∈ roots, ∀ i, ¬ Closure r i i)
    (local' : ∀ r ∈ roots, ∀ a b : Fin n, a.val<b.val → b.val<a.val+w →
      Closure r a b ∨ Closure r b a)
    (avoid : ∀ r ∈ roots, RootPairAvoid k r) :
    Forces k n ↔ ∀ r ∈ roots, ∃ d, 2*d≤(n-w)*(n-w+1) ∧ LongTree k d r := by
  constructor
  · intro hf r hr
    exact long_window_refinement hk r (acyc r hr) (local' r hr) (avoid r hr) hf
  · intro h x hx
    rcases cover x hx with hp | ⟨r,hr,hx'⟩
    · exact ⟨2,by decide,hp⟩
    · obtain ⟨d,hd,ht⟩ := h r hr
      obtain ⟨t,ht',hs⟩ := long_tree_sound ht x hx hx'
      exact ⟨t,by omega,hs⟩

#print axioms incomparable_add_acyclic
#print axioms long_tree_sound
#print axioms long_refinement_complete
#print axioms long_window_refinement
#print axioms exact_long_refinement_equivalence
end Nightfall.Shuffle
