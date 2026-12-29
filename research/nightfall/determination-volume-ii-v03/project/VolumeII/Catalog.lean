import VolumeII.Interrogation
namespace VolumeII.Bench
open Panel Finset Questions

/-- First generate the increasing predicates on the Boolean cube.
The second obligation has to fail on the empty set. -/
def families (n : Nat) : List Nat × List Nat :=
  let qs := queries n
  let left := qs.map fun (w,s,_) => erosion n w s
  let right := qs.map fun (w,s,t) => erosion n w (s+2*t)
  let test := fun (a : List Nat) (r : Nat) => indices a (fun m => m &&& r == m)
  let family := increasing n
  (family.map (test left), (family.filter fun a => !a.testBit 0).map (test right))

def complete (J M : List ℕ) := (J.flatMap fun a => M.map (fun b => a &&& b)).toFinset
def service (n : ℕ) := complete (families n).1 (families n).2
def columns (n : ℕ) : List ℕ :=
  ((queries n).zipIdx.filter fun p => p.1.2.1 == 0).map Prod.snd

def tests (l : List ℕ) := l.foldr (fun i m => (1 <<< i) ||| m) 0
def project (l : List ℕ) (x : ℕ) := x &&& tests l
def observed (s b : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, (∀ i ∈ b, x.testBit i = y.testBit i) → x = y

def fits (p : Plan) (J M : List ℕ) :=
  J.all fun a => M.all fun b => recognizes p (a &&& b)
def presented (ps : List (ℕ × ℕ)) := ps.map (fun t => t.1 &&& t.2)
def witnesses (ps : List (ℕ × ℕ)) (J M : List ℕ) :=
  ps.all fun t => J.contains t.1 && M.contains t.2

theorem test_bits (l : List ℕ) (i : ℕ) : (tests l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [tests]
  | cons a l ih =>
    change ((1 <<< a) ||| tests l).testBit i = true ↔ _
    rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    simp [eq_comm]

theorem projection {l : List ℕ} {x y : ℕ}
    (h : ∀ i ∈ l.toFinset, x.testBit i = y.testBit i) : project l x = project l y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [project,Nat.testBit_and]
  cases e : (tests l).testBit i
  · simp
  · rw [h _ (List.mem_toFinset.mpr ((test_bits l i).mp e))]

theorem fits_append (p : Plan) (J K M : List ℕ) :
    fits p (J++K) M = (fits p J M && fits p K M) := by simp [fits]

theorem upper {p : Plan} {J M : List ℕ} {w d : ℕ} (h : legal w p d) (ok : fits p J M) :
    Tree (bit w) d (complete J M) ∧ (complete J M).card ≤ leaves p := by
  apply strategy p h
  intro x hx
  obtain ⟨a,ma,b,mb,rfl⟩ := by
    simpa only [complete,List.mem_toFinset,List.mem_flatMap,List.mem_map] using hx
  exact List.all_eq_true.mp (List.all_eq_true.mp ok a ma) b mb

theorem realizes {ps : List (ℕ × ℕ)} {J M : List ℕ} (ok : witnesses ps J M) :
    (presented ps).toFinset ⊆ complete J M := by
  intro x m
  obtain ⟨⟨a,b⟩,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  have h := List.all_eq_true.mp ok _ mem
  simp at h
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,h.1,List.mem_map.mpr ⟨b,h.2,rfl⟩⟩)

def unique (xs l : List ℕ) : Prop := (xs.map (project l)).IsChain (· < ·)

theorem census {ps : List (ℕ × ℕ)} {J M l : List ℕ} {p : Plan} {w d : ℕ}
    (h : legal w p d) (ok : fits p J M) (witness : witnesses ps J M)
    (distinct : unique (presented ps) l) (size : leaves p = ps.length) :
    Tree (bit w) d (complete J M) ∧ (complete J M).card = ps.length ∧
    complete J M = (presented ps).toFinset ∧ observed (complete J M) l.toFinset := by
  have nd := (List.IsChain.pairwise distinct).nodup
  have cn : (presented ps).toFinset.card = ps.length := by
    rw [List.toFinset_card_of_nodup (List.Nodup.of_map _ nd)]
    simp [presented]
  obtain ⟨tree,bound⟩ := upper h ok
  have eq := Finset.eq_of_subset_of_card_le (realizes witness) (bound.trans_eq (size.trans cn.symm))
  rw [←eq] at tree ⊢
  refine ⟨tree,cn,rfl,?_⟩
  intro x mx y my e
  exact List.inj_on_of_nodup_map nd (List.mem_toFinset.mp mx) (List.mem_toFinset.mp my) (projection e)

def necessary (xs : List ℕ) (es : List (ℕ × ℕ)) :=
  es.all fun t => xs.contains t.2 && xs.contains (t.2 ^^^ (1 <<< t.1))

theorem force {xs : List ℕ} {es : List (ℕ × ℕ)} {sel : Finset ℕ}
    (pairs : necessary xs es) (h : observed xs.toFinset sel) :
    (es.map Prod.fst).toFinset ⊆ sel := by
  intro i m
  obtain ⟨⟨a,x⟩,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  have g := List.all_eq_true.mp pairs _ mem
  simp at g
  by_contra bad
  have eq := h x (List.mem_toFinset.mpr g.1) _ (List.mem_toFinset.mpr g.2) (by
    intro j hj
    have ne : a ≠ j := by rintro rfl;exact bad hj
    simp [Nat.testBit_xor,Nat.one_shiftLeft,ne])
  have b := congrArg (fun z => z.testBit a) eq
  simp [Nat.testBit_xor,Nat.one_shiftLeft] at b

end VolumeII.Bench
