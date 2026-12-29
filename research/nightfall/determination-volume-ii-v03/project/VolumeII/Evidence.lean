import VolumeII.Base
/-! Cuts, packing and exceptional dependencies, chapters 7 and 10.
The rooted-tree interface is the ancestor order. A connected support
has a top and includes every segment from its top to each of its vertices. -/
namespace VolumeII.Evidence
open Finset
variable {V I : Type} [DecidableEq V] [DecidableEq I]

theorem cuts [Fintype V] (ok : Finset V → Prop) (mono : Monotone ok) (s : Finset V) :
    ok s ↔ ∀ f : Finset V, ¬ ok f → (∀ g, f ⊂ g → ok g) → ∃ x ∈ s, x ∉ f := by
  classical
  constructor
  · intro h f n _
    by_contra! hn
    exact n (mono (show s ⊆ f from fun _ a => hn _ a) h)
  · intro h
    by_contra bad
    let fs := univ.filter (fun f : Finset V => s ⊆ f ∧ ¬ok f)
    obtain ⟨f,hf,upper⟩ := exists_max_image fs card
      ⟨s,mem_filter.mpr ⟨mem_univ _,Subset.rfl,bad⟩⟩
    obtain ⟨_,inc,n⟩ := mem_filter.mp hf
    have maxf (g : Finset V) (e : f ⊂ g) : ok g := by
      by_contra no
      exact (not_le.mpr (card_lt_card e)) (upper _ (mem_filter.mpr ⟨mem_univ _,inc.trans e.1,no⟩))
    obtain ⟨x,a,b⟩ := h f n maxf
    exact b (inc a)

structure TreeSupports (D : I → Finset V) where
  depth : V → ℕ
  above : V → V → Prop
  top : I → V
  root : ∀ i, top i ∈ D i
  first : ∀ i v, v ∈ D i → above (top i) v
  chain : ∀ a b v, above a v → above b v → depth a ≤ depth b → above a b
  segment : ∀ i u v, v ∈ D i → above (top i) u → above u v → u ∈ D i

variable {D : I → Finset V}
omit [DecidableEq V] [DecidableEq I] in
theorem mark (T : TreeSupports D) (i j : I) (z : V) (a : z ∈ D i) (b : z ∈ D j)
    (l : T.depth (T.top j) ≤ T.depth (T.top i)) : T.top i ∈ D j :=
  T.segment j _ _ b (T.chain _ _ _ (T.first j z b) (T.first i z a) l) (T.first i z a)

def Packed (D : I → Finset V) (s : Finset I) :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ v, v ∈ D i → v ∈ D j → i = j

theorem pack_pierce (T : TreeSupports D) (s : Finset I) :
    ∃ p ⊆ s, Packed D p ∧ ∃ c : Finset V, c.card ≤ p.card ∧ ∀ i ∈ s, ∃ v ∈ c, v ∈ D i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨i,mi,deep⟩ := exists_max_image s (fun i => T.depth (T.top i)) h
      let rest := s.filter fun j => T.top i ∉ D j
      have sub : rest ⊆ s := filter_subset .. 
      have no : i ∉ rest := fun z => (mem_filter.mp z).2 (T.root i)
      have lt : rest ⊂ s := ⟨sub,fun e => no (e mi)⟩
      obtain ⟨p,pd,dis,c,l,hc⟩ := ih rest lt
      have avoid (j) (hj : j ∈ p) (v) (a : v ∈ D i) (b : v ∈ D j) : False :=
        (mem_filter.mp (pd hj)).2 (mark T i j v a b (deep j (sub (pd hj))))
      refine ⟨insert i p,insert_subset mi (pd.trans sub),?_,insert (T.top i) c,?_,?_⟩
      · intro j mj k mk v a b
        rcases mem_insert.mp mj with rfl|m <;> rcases mem_insert.mp mk with rfl|n
        · rfl
        · exact (avoid _ n _ a b).elim
        · exact (avoid _ m _ b a).elim
        · exact dis _ m _ n _ a b
      · rw [card_insert_of_notMem (show i ∉ p from fun e => no (pd e))]
        exact (card_insert_le _ _).trans (by omega)
      · intro j mj
        by_cases b : T.top i ∈ D j
        · exact ⟨_,mem_insert_self ..,b⟩
        obtain ⟨v,vc,vj⟩ := hc j (mem_filter.mpr ⟨mj,b⟩)
        exact ⟨v,mem_insert_of_mem vc,vj⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,by simp,by simp [Packed],∅,by simp⟩

def Survives (D : I → Finset V) (s : Finset I) (k : ℕ) :=
  ∀ c : Finset V, c.card ≤ k → ∃ i ∈ s, Disjoint c (D i)

omit [DecidableEq I] [DecidableEq V] in
theorem disjoint_suffices {s p : Finset I} {k : ℕ} (sub : p ⊆ s) (a : Packed D p)
    (l : k < p.card) : Survives D s k := by
  classical
  intro c size
  by_contra! bad
  have witness (i : p) : ∃ v ∈ c, v ∈ D i := by
    by_contra! no
    exact bad i (sub i.property) (disjoint_left.mpr fun v h => no _ h)
  choose f hf using witness
  let g : p → c := fun i => ⟨f i,(hf i).1⟩
  have inj : Function.Injective g := by
    intro i j e
    have h : f i = f j := congrArg Subtype.val e
    exact Subtype.ext (a _ i.property _ j.property (f i) (hf i).2 (by rw [h];exact (hf j).2))
  have h : p.card ≤ c.card := by simpa using Fintype.card_le_of_injective g inj
  omega

theorem tree_test (T : TreeSupports D) (s : Finset I) (k : ℕ) :
    Survives D s k ↔ ∃ p ⊆ s, Packed D p ∧ k < p.card := by
  constructor
  · intro h
    obtain ⟨p,d,a,c,l,g⟩ := pack_pierce T s
    refine ⟨p,d,a,?_⟩
    by_contra! n
    obtain ⟨i,m,u⟩ := h c (l.trans n)
    obtain ⟨v,b,e⟩ := g i m
    exact disjoint_left.mp u b e
  · rintro ⟨p,d,a,l⟩
    exact disjoint_suffices d a l

omit [DecidableEq V] in
theorem exception_union (js : Finset (Finset V)) (p : Finset V → Finset I) (k : ℕ)
    (size : ∀ j ∈ js, (p j).card ≤ k-j.card+1) :
    (js.biUnion p).card ≤ ∑ j ∈ js, (k-j.card+1) :=
  card_biUnion_le.trans (sum_le_sum size)

theorem gap_mean (k n : ℕ) (h : k ≤ n) (e : ℝ)
    (balance : ((n:ℝ)-k+1)*e = k) :
    e+1 = (n+1 : ℝ)/(n-k+1) := by
  have a : (k:ℝ) ≤ n := by exact_mod_cast h
  apply (eq_div_iff (by linarith : (n:ℝ)-k+1 ≠ 0)).mpr
  linarith
end VolumeII.Evidence
