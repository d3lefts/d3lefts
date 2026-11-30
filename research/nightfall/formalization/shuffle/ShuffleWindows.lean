import ShuffleGeometry

set_option autoImplicit false
namespace Nightfall.Shuffle

def WindowLabels (w L : Nat) (p : Nat → Nat → Nat) : Prop :=
  (∀ s i j, s < L → i < w → j < w → p s i = p s j → i = j) ∧
  (∀ s i j, s+1 < L → i+1 < w → j+1 < w →
     (p s (i+1) < p s (j+1) ↔ p (s+1) i < p (s+1) j))

def WindowRealization (w L : Nat) (p : Nat → Nat → Nat) (x : Nat → Nat) : Prop :=
  (∀ i j, i < w-1+L → j < w-1+L → x i = x j → i = j) ∧
  (∀ s i j, s < L → i < w → j < w →
    (x (s+i) < x (s+j) ↔ p s i < p s j))

/-- Gluing all overlapping standardized windows, not just one step.
    Values are distinct naturals; replacing them by ranks gives a permutation. -/
theorem window_gluing (w L : Nat) (hw : 2 ≤ w)
    (p : Nat → Nat → Nat) (hp : WindowLabels w L p) :
    ∃ x : Nat → Nat, WindowRealization w L p x := by
  induction L with
  | zero =>
    refine ⟨id, ?_, ?_⟩
    · intro i j _ _ he
      exact he
    · intro s i j hs hi hj
      omega
  | succ L ih =>
    by_cases hzero : L = 0
    · subst L
      refine ⟨p 0, ?_, ?_⟩
      · intro i j hi hj he
        exact hp.1 0 i j (by omega) (by omega) (by omega) he
      · intro s i j hs hi hj
        have he : s=0 := by omega
        subst s
        simp
    · have hprev : WindowLabels w L p := by
        refine ⟨?_,?_⟩
        · intro s i j hs hi hj he
          exact hp.1 s i j (by omega) hi hj he
        · intro s i j hs hi hj
          exact hp.2 s i j (by omega) hi hj
      obtain ⟨x,hx⟩ := ih hprev
      let n := w-1+L
      let z := w-1
      have hn : n=L+z := by dsimp [n,z]; omega
      have shared : ∀ i j, i < z → j < z →
          (x (L+i) < x (L+j) ↔ p L i < p L j) := by
        intro i j hi hj
        have hs := hx.2 (L-1) (i+1) (j+1) (by omega) (by dsimp [z] at hi; omega) (by dsimp [z] at hj; omega)
        have h0 := hp.2 (L-1) i j (by omega) (by dsimp [z] at hi; omega) (by dsimp [z] at hj; omega)
        have he : L-1+1=L := by omega
        rw [he] at h0
        have hi' : L-1+(i+1)=L+i := by omega
        have hj' : L-1+(j+1)=L+j := by omega
        rw [hi',hj'] at hs
        exact hs.trans h0
      let lo := ((List.range z).filter (fun i => decide (p L i < p L z))).map (fun i => x (L+i))
      let hi := ((List.range z).filter (fun i => decide (p L z < p L i))).map (fun i => x (L+i))
      have hlohi : ∀ a ∈ lo, ∀ b ∈ hi, a < b := by
        intro a ha b hb
        obtain ⟨i,him,hir⟩ := List.mem_map.mp ha
        obtain ⟨j,hjm,hjr⟩ := List.mem_map.mp hb
        have hif := List.mem_filter.mp him
        have hjf := List.mem_filter.mp hjm
        have hil := List.mem_range.mp hif.1
        have hjl := List.mem_range.mp hjf.1
        have hlt : p L i < p L z := of_decide_eq_true hif.2
        have hgt : p L z < p L j := of_decide_eq_true hjf.2
        rw [← hir,← hjr]
        exact (shared i j hil hjl).mpr (Nat.lt_trans hlt hgt)
      obtain ⟨c,hshift,hne,hlo,hhi⟩ := rank_insertion lo hi hlohi
      let y := fun q : Nat => if q=n then c else shiftRank c (x q)
      have old : ∀ q, q<n → y q=shiftRank c (x q) := by
        intro q hq
        simp [y,show q≠n by omega]
      have yn : y n=c := by simp [y]
      have yshared : ∀ i, i<z →
          (y (L+i)<c ↔ p L i<p L z) ∧ (c<y (L+i) ↔ p L z<p L i) := by
        intro i h_i
        have hpos : L+i<n := by omega
        have hvalne : p L i ≠ p L z := by
          intro he
          have hEq := hp.1 L i z (by omega) (by dsimp [z] at h_i; omega) (by dsimp [z]; omega) he
          omega
        have hLo : p L i<p L z → y (L+i)<c := by
          intro hlt
          rw [old _ hpos]
          apply hlo
          apply List.mem_map.mpr
          exact ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr h_i,decide_eq_true hlt⟩,rfl⟩
        have hHi : p L z<p L i → c<y (L+i) := by
          intro hlt
          rw [old _ hpos]
          apply hhi
          apply List.mem_map.mpr
          exact ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr h_i,decide_eq_true hlt⟩,rfl⟩
        exact ⟨⟨fun h => by
          by_cases hh : p L i<p L z
          · exact hh
          · have hh' : p L z<p L i := by omega
            have hz := hHi hh'
            omega, hLo⟩,⟨fun h => by
          by_cases hh : p L z<p L i
          · exact hh
          · have hh' : p L i<p L z := by omega
            have hz := hLo hh'
            omega,hHi⟩⟩
      refine ⟨y, ?_, ?_⟩
      · intro i j hi' hj' he
        have hi₀ : i≤n := by dsimp [n] at *; omega
        have hj₀ : j≤n := by dsimp [n] at *; omega
        by_cases hin : i=n
        · subst i
          by_cases hjn : j=n
          · exact hjn.symm
          · rw [yn,old j (by omega)] at he
            exact False.elim (hne (x j) he.symm)
        · by_cases hjn : j=n
          · subst j
            rw [old i (by omega),yn] at he
            exact False.elim (hne (x i) he)
          · rw [old i (by omega),old j (by omega)] at he
            have hEq : x i=x j := by
              by_cases hlt : x i<x j
              · have hh := (hshift (x i) (x j)).mpr hlt
                omega
              · by_cases hgt : x j<x i
                · have hh := (hshift (x j) (x i)).mpr hgt
                  omega
                · omega
            exact hx.1 i j (by dsimp [n] at *; omega) (by dsimp [n] at *; omega) hEq
      · intro s i j hs h_i h_j
        by_cases hlast : s=L
        · subst s
          have hi₀ : i≤z := by dsimp [z]; omega
          have hj₀ : j≤z := by dsimp [z]; omega
          by_cases hiz : i=z
          · subst i
            rw [← hn,yn]
            by_cases hjz : j=z
            · subst j
              rw [← hn,yn]
              simp
            · exact (yshared j (by omega)).2
          · by_cases hjz : j=z
            · subst j
              rw [← hn,yn]
              exact (yshared i (by omega)).1
            · rw [old _ (by omega),old _ (by omega),hshift]
              exact shared i j (by omega) (by omega)
        · have hs' : s<L := by omega
          rw [old _ (by dsimp [n]; omega),old _ (by dsimp [n]; omega),hshift]
          exact hx.2 s i j hs' h_i h_j

/-- The list of initially unobserved pairs in a width-w window system. -/
def farOffsets : Nat → List (Nat × Nat)
  | 0 => []
  | m+1 => farOffsets m ++ (List.range (m+1)).map (fun a => (a,m))

theorem farOffsets_mem {m a b : Nat} (hab : a≤b) (hb : b<m) :
    (a,b) ∈ farOffsets m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : b=m
    · subst b
      apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨a,List.mem_range.mpr (by omega),rfl⟩
    · exact List.mem_append.mpr (Or.inl (ih (by omega)))

theorem farOffsets_length (m : Nat) :
    2*(farOffsets m).length = m*(m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [farOffsets,List.length_append,List.length_map,List.length_range]
    rw [Nat.mul_add,ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

def distantPairs (n w : Nat) : List (Fin n × Fin n) :=
  (farOffsets (n-w)).filterMap (fun ab =>
    if ha : ab.1<n then
      if hb : w+ab.2<n then some (⟨ab.1,ha⟩,⟨w+ab.2,hb⟩) else none
    else none)

theorem filterMap_len_le {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.filterMap f).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : f x <;> simp [List.filterMap,h] <;> omega

theorem distantPairs_bound (n w : Nat) :
    2*(distantPairs n w).length ≤ (n-w)*(n-w+1) := by
  unfold distantPairs
  have hh := filterMap_len_le
    (fun ab : Nat×Nat => if ha : ab.1<n then
      if hb : w+ab.2<n then some ((⟨ab.1,ha⟩ : Fin n),(⟨w+ab.2,hb⟩ : Fin n)) else none else none)
    (farOffsets (n-w))
  have he := farOffsets_length (n-w)
  omega

theorem distantPairs_mem {n w : Nat} (a b : Fin n)
    (h : a.val+w≤b.val) : (a,b) ∈ distantPairs n w := by
  have hb : b.val-w<n-w := by have h₀ := b.isLt; omega
  have ha : a.val≤b.val-w := by omega
  have hm := farOffsets_mem ha hb
  apply List.mem_filterMap.mpr
  refine ⟨(a.val,b.val-w),hm,?_⟩
  have he : w+(b.val-w)=b.val := by omega
  simp [a.isLt,b.isLt,he]

theorem window_refinement_bound {n k w : Nat} (hk : 0<k)
    (r : Comparison n) (hlocal : ∀ a b : Fin n, a.val < b.val →
      b.val<a.val+w → Closure r a b ∨ Closure r b a)
    (hf : Forces k n) :
    ∃ d, 2*d≤(n-w)*(n-w+1) ∧ ProofTree k d r := by
  have hcov : CompleteOutside r (distantPairs n w) := by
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
  obtain ⟨d,hd,ht⟩ := finite_refinement_complete hk hf (distantPairs n w) r hcov
  have hh := distantPairs_bound n w
  exact ⟨d,by omega,ht⟩

#print axioms window_gluing
#print axioms farOffsets_length
#print axioms distantPairs_bound
#print axioms window_refinement_bound
end Nightfall.Shuffle
