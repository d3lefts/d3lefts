import Mathlib

/-! A sound exhaustive binary-subspace exclusion engine. The search uses
canonical pivot-zero representatives of the quotient by the smallest
nonzero vector. The correctness proof uses exact cardinal halving by
XOR translation, not an assumption about the external search. -/
namespace Nightfall.GEv6
open Finset

inductive MaskTrie where
  | empty
  | leaf
  | branch (lo hi : MaskTrie)

/-- Empty and leaf nodes have empty children. Separating these projections
from recursion gives a uniform induction equation for every tree shape. -/
def trieLo : MaskTrie → MaskTrie
  | .branch lo _ => lo
  | _ => .empty

def trieHi : MaskTrie → MaskTrie
  | .branch _ hi => hi
  | _ => .empty

def trieMember : ℕ → MaskTrie → ℕ → Bool
  | 0, .leaf, _ => true
  | 0, _, _ => false
  | d+1, t, x =>
    if x % 2 = 0 then trieMember d (trieLo t) (x/2)
    else trieMember d (trieHi t) (x/2)

def trieInsert : ℕ → MaskTrie → ℕ → MaskTrie
  | 0, _, _ => .leaf
  | d+1, t, x =>
    if x % 2 = 0 then .branch (trieInsert d (trieLo t) (x/2)) (trieHi t)
    else .branch (trieLo t) (trieInsert d (trieHi t) (x/2))

theorem trie_empty_false (d x : ℕ) : trieMember d .empty x = false := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    simp only [trieMember,trieLo,trieHi]
    split <;> exact ih _

theorem trie_insert_correct (d : ℕ) (t : MaskTrie) (x y : ℕ)
    (hx : x < 2^d) (hy : y < 2^d) :
    trieMember d (trieInsert d t x) y = true ↔
      y = x ∨ trieMember d t y = true := by
  induction d generalizing t x y with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    subst x; subst y
    simp [trieInsert,trieMember]
  | succ d ih =>
    have hx' : x/2 < 2^d := by rw [Nat.pow_succ] at hx; omega
    have hy' : y/2 < 2^d := by rw [Nat.pow_succ] at hy; omega
    by_cases hxp : x%2 = 0 <;> by_cases hyp : y%2 = 0
    · have he : y/2 = x/2 ↔ y = x := by omega
      simp only [trieInsert,trieMember,hxp,hyp,if_true,trieLo]
      change trieMember d (trieInsert d (trieLo t) (x/2)) (y/2) = true ↔
        y = x ∨ trieMember d (trieLo t) (y/2) = true
      rw [ih (trieLo t) (x/2) (y/2) hx' hy',he]
    · have he : y ≠ x := by omega
      simp only [trieInsert,trieMember,hxp,hyp,if_true,if_false,trieHi,he,false_or]
    · have he : y ≠ x := by omega
      simp only [trieInsert,trieMember,hxp,hyp,if_true,if_false,trieLo,he,false_or]
    · have he : y/2 = x/2 ↔ y = x := by omega
      simp only [trieInsert,trieMember,hxp,hyp,if_false,trieHi]
      change trieMember d (trieInsert d (trieHi t) (x/2)) (y/2) = true ↔
        y = x ∨ trieMember d (trieHi t) (y/2) = true
      rw [ih (trieHi t) (x/2) (y/2) hx' hy',he]

def trieOfList {n : ℕ} (C : List (BitVec n)) : MaskTrie :=
  C.foldr (fun x t => trieInsert n t x.toNat) .empty

theorem trieOfList_correct {n : ℕ} (C : List (BitVec n)) (x : BitVec n) :
    trieMember n (trieOfList C) x.toNat = true ↔ x ∈ C := by
  induction C with
  | nil => simp [trieOfList,trie_empty_false]
  | cons a C ih =>
    change trieMember n (trieInsert n (trieOfList C) a.toNat) x.toNat = true ↔ x ∈ a::C
    rw [trie_insert_correct n _ a.toNat x.toNat a.isLt x.isLt, ih, BitVec.toNat_inj]
    simp

/-- Candidate vectors of a quotient by v: zero at its leading pivot,
larger than v (which was the minimum), and both elements of its
two-element coset present in the old candidate set. -/
def nextXorCandidatesWith {n : ℕ} (C : List (BitVec n)) (tr : MaskTrie)
    (v : BitVec n) : List (BitVec n) :=
  C.filter fun x =>
    decide (v.toNat < x.toNat) && !x.getLsbD v.toNat.log2 &&
      trieMember n tr (x ^^^ v).toNat

def nextXorCandidates {n : ℕ} (C : List (BitVec n)) (v : BitVec n) : List (BitVec n) :=
  nextXorCandidatesWith C (trieOfList C) v

theorem mem_nextXorCandidates {n : ℕ} (C : List (BitVec n)) (v x : BitVec n) :
    x ∈ nextXorCandidates C v ↔
      x ∈ C ∧ v.toNat < x.toNat ∧ x.getLsbD v.toNat.log2 = false ∧ (x ^^^ v) ∈ C := by
  have ht := trieOfList_correct C (x ^^^ v)
  simp only [nextXorCandidates,nextXorCandidatesWith,List.mem_filter,Bool.and_eq_true,
    decide_eq_true_eq,Bool.not_eq_true',ht,and_assoc]

def xorExcludes {n : ℕ} : ℕ → List (BitVec n) → Bool
  | 0, _ => false
  | d+1, C =>
    if C.length < 2^(d+1)-1 then true
    else
      let tr := trieOfList C
      C.all fun v => xorExcludes d (nextXorCandidatesWith C tr v)

def XorSpace {n : ℕ} (H : Finset (BitVec n)) : Prop :=
  (0 : BitVec n) ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, x ^^^ y ∈ H

def pivotHalf {n : ℕ} (H : Finset (BitVec n)) (b : ℕ) : Finset (BitVec n) :=
  H.filter fun x => x.getLsbD b = false

theorem pivot_half_space {n : ℕ} (H : Finset (BitVec n)) (hH : XorSpace H) (b : ℕ) :
    XorSpace (pivotHalf H b) := by
  refine ⟨?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨hH.1, by simp⟩
  · intro x hx y hy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    apply Finset.mem_filter.mpr
    exact ⟨hH.2 x hx'.1 y hy'.1,by simp [hx'.2,hy'.2]⟩

/-- XOR by a vector with pivot bit one pairs the two halves exactly. -/
theorem pivot_half_card {n : ℕ} (H : Finset (BitVec n)) (hH : XorSpace H)
    (v : BitVec n) (hv : v ∈ H) (b : ℕ) (hb : v.getLsbD b = true) :
    2*(pivotHalf H b).card = H.card := by
  classical
  let H₀ := pivotHalf H b
  let H₁ := H.filter fun x => ¬ x.getLsbD b = false
  have hpair : H₀.card = H₁.card := by
    apply Finset.card_bij (fun x _ => x ^^^ v)
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hH.2 _ hx'.1 _ hv,by simp [hx'.2,hb]⟩
    · intro x _ y _ he
      exact (BitVec.xor_left_inj v).mp he
    · intro y hy
      have hy' := Finset.mem_filter.mp hy
      have hybit : y.getLsbD b = true := by
        cases h : y.getLsbD b <;> simp_all
      refine ⟨y ^^^ v, Finset.mem_filter.mpr
        ⟨hH.2 _ hy'.1 _ hv,by simp [hybit,hb]⟩,?_⟩
      rw [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  have hsum : H₀.card + H₁.card = H.card :=
    Finset.card_filter_add_card_filter_not (s := H) (fun x => x.getLsbD b = false)
  change 2*H₀.card = H.card
  omega

theorem xorSpace_min_nonzero {n : ℕ} (H : Finset (BitVec n)) (hH : XorSpace H)
    (hcard : 2 ≤ H.card) :
    ∃ v ∈ H, v ≠ 0 ∧ ∀ x ∈ H, x ≠ 0 → v.toNat ≤ x.toNat := by
  classical
  have hc := Finset.card_erase_of_mem hH.1
  have hne : (H.erase 0).Nonempty := Finset.card_pos.mp (by omega)
  let S := (H.erase 0).image BitVec.toNat
  have hS : S.Nonempty := hne.image _
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
  have hv' := Finset.mem_erase.mp hv
  refine ⟨v,hv'.2,hv'.1,?_⟩
  intro x hx hxn
  rw [he]
  exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨hxn,hx⟩,rfl⟩)

theorem leading_pivot_one {n : ℕ} (v : BitVec n) (hv : v ≠ 0) :
    v.getLsbD v.toNat.log2 = true := by
  have hn : v.toNat ≠ 0 := by
    intro h
    apply hv
    exact BitVec.toNat_inj.mp (by simpa using h)
  exact Nat.testBit_log2 hn

theorem half_candidates {n : ℕ} (H : Finset (BitVec n)) (hH : XorSpace H)
    (C : List (BitVec n)) (hC : ∀ x ∈ H, x ≠ 0 → x ∈ C)
    (v : BitVec n) (hv : v ∈ H) (hv0 : v ≠ 0)
    (hmin : ∀ x ∈ H, x ≠ 0 → v.toNat ≤ x.toNat) :
    ∀ x ∈ pivotHalf H v.toNat.log2, x ≠ 0 → x ∈ nextXorCandidates C v := by
  intro x hx hx0
  have hx' := Finset.mem_filter.mp hx
  have hb := leading_pivot_one v hv0
  have hxv : x ≠ v := by
    intro he
    rw [he,hb] at hx'
    exact Bool.noConfusion hx'.2
  have hn : x ^^^ v ≠ 0 := by
    intro h
    exact hxv (BitVec.xor_eq_zero_iff.mp h)
  have hlt : v.toNat < x.toNat := by
    apply lt_of_le_of_ne (hmin x hx'.1 hx0)
    intro he
    exact hxv (BitVec.toNat_inj.mp he.symm)
  exact (mem_nextXorCandidates C v x).mpr
    ⟨hC x hx'.1 hx0,hlt,hx'.2,hC (x ^^^ v) (hH.2 x hx'.1 v hv) hn⟩

/-- Exhaustive negative search is a proof of a dimension bound. A space
of cardinal at least 2^d has 2^d-1 nonzero candidates, and its quotient
by its minimum nonzero vector is again an XOR-space of half the size. -/
theorem xor_excludes_sound {n : ℕ} :
    ∀ d (C : List (BitVec n)), xorExcludes d C = true →
      ∀ H : Finset (BitVec n), XorSpace H →
        (∀ x ∈ H, x ≠ 0 → x ∈ C) → H.card < 2^d := by
  intro d
  induction d with
  | zero =>
    intro C h
    simp [xorExcludes] at h
  | succ d ih =>
    intro C hc H hH hC
    by_contra! hlarge
    have hCbound : H.card-1 ≤ C.length := by
      have hs : H.erase 0 ⊆ C.toFinset := by
        intro x hx
        have he := Finset.mem_erase.mp hx
        exact List.mem_toFinset.mpr (hC x he.2 he.1)
      have h := (Finset.card_le_card hs).trans (List.toFinset_card_le C)
      rwa [Finset.card_erase_of_mem hH.1] at h
    have hlen : ¬ C.length < 2^(d+1)-1 := by omega
    have hall : C.all (fun v => xorExcludes d (nextXorCandidates C v)) = true := by
      simpa [xorExcludes,hlen,nextXorCandidates] using hc
    have htwo : 2 ≤ H.card := by
      have hp := Nat.two_pow_pos d
      rw [Nat.pow_succ] at hlarge
      omega
    obtain ⟨v,hv,hv0,hmin⟩ := xorSpace_min_nonzero H hH htwo
    have hvC := hC v hv hv0
    have hcheck := List.all_eq_true.mp hall v hvC
    have hhalf := pivot_half_card H hH v hv v.toNat.log2 (leading_pivot_one v hv0)
    have hlt := ih (nextXorCandidates C v) hcheck (pivotHalf H v.toNat.log2)
      (pivot_half_space H hH _) (half_candidates H hH C hC v hv hv0 hmin)
    rw [Nat.pow_succ] at hlarge
    omega

/-- A successful root-branch check excludes any H of size at least 2^(d+1)
whose smallest nonzero element is the chosen root. -/
theorem xor_root_excludes {n : ℕ} (d : ℕ) (C : List (BitVec n)) (v : BitVec n)
    (hcheck : xorExcludes d (nextXorCandidates C v) = true)
    (H : Finset (BitVec n)) (hH : XorSpace H)
    (hC : ∀ x ∈ H, x ≠ 0 → x ∈ C)
    (hv : v ∈ H) (hv0 : v ≠ 0)
    (hmin : ∀ x ∈ H, x ≠ 0 → v.toNat ≤ x.toNat) :
    H.card < 2^(d+1) := by
  have hhalf := pivot_half_card H hH v hv v.toNat.log2 (leading_pivot_one v hv0)
  have hlt := xor_excludes_sound d _ hcheck (pivotHalf H v.toNat.log2)
    (pivot_half_space H hH _) (half_candidates H hH C hC v hv hv0 hmin)
  rw [Nat.pow_succ]
  omega

end Nightfall.GEv6
