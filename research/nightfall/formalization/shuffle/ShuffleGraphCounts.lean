import ShuffleGeometry

set_option autoImplicit false
namespace Nightfall.Shuffle.Graph

def fac : Nat → Nat
  | 0 => 1
  | n+1 => fac n * (n+1)

def countLess : List Nat → Nat → Nat
  | [], _ => 0
  | a::as, x => (if a<x then 1 else 0) + countLess as x

def atNat : List Nat → Nat → Nat
  | [], _ => 0
  | a::_, 0 => a
  | _::as, i+1 => atNat as i

def eraseAt : List Nat → Nat → List Nat
  | [], _ => []
  | _::as, 0 => as
  | a::as, i+1 => a::eraseAt as i

/-- Mixed-radix code, with the last position first in the list. -/
def rankRev : List Nat → Nat
  | [] => 0
  | a::as => rankRev as * (as.length+1) + countLess as a

def decodeRev : Nat → Nat → List Nat
  | 0, _ => []
  | n+1,r =>
      let z := r%(n+1)
      z :: (decodeRev n (r/(n+1))).map (shiftRank z)

theorem decodeRev_length (n r : Nat) : (decodeRev n r).length=n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp [decodeRev,ih]

theorem countLess_le (xs : List Nat) (x : Nat) : countLess xs x≤xs.length := by
  induction xs with
  | nil => simp [countLess]
  | cons a as ih =>
    by_cases h : a<x <;> simp [countLess,h] <;> omega

theorem rankRev_bound (xs : List Nat) : rankRev xs < fac xs.length := by
  induction xs with
  | nil => decide
  | cons a as ih =>
    have h₁ := countLess_le as a
    have h₂ := Nat.mul_le_mul_right (as.length+1) (show rankRev as+1≤fac as.length by omega)
    rw [Nat.add_mul,Nat.one_mul] at h₂
    simp only [rankRev,List.length_cons,fac]
    omega

theorem countLess_shift (xs : List Nat) (c x : Nat) :
    countLess (xs.map (shiftRank c)) (shiftRank c x)=countLess xs x := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp [countLess,shiftRank_lt_iff,ih]

theorem rankRev_shift (xs : List Nat) (c : Nat) :
    rankRev (xs.map (shiftRank c))=rankRev xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [rankRev,countLess_shift,ih]

theorem countLess_shift_cut (xs : List Nat) (c z : Nat) :
    countLess (xs.map (shiftRank c)) z =
      countLess xs (if z≤c then z else z-1) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have he : shiftRank c a < z ↔ a < (if z≤c then z else z-1) := by
      by_cases h : z≤c <;> by_cases ha : a<c <;> simp [shiftRank,h,ha] <;> omega
    simp [countLess,he,ih]

theorem countLess_decode (n r z : Nat) (hr : r<fac n) :
    countLess (decodeRev n r) z=min n z := by
  induction n generalizing r z with
  | zero => simp [decodeRev,countLess]
  | succ n ih =>
    let c := r%(n+1)
    have hc : c<n+1 := Nat.mod_lt _ (by omega)
    have hq : r/(n+1)<fac n := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<n+1)).mpr
      simpa [fac] using hr
    change (if c<z then 1 else 0) +
      countLess ((decodeRev n (r/(n+1))).map (shiftRank c)) z = min (n+1) z
    rw [countLess_shift_cut,ih _ _ hq]
    by_cases hz : z≤c
    · have hn : ¬ c<z := by omega
      simp [hz,hn,Nat.min_eq_right (show z≤n by omega),
        Nat.min_eq_right (show z≤n+1 by omega)]
    · have hcz : c<z := by omega
      simp only [hz,hcz,if_true,if_false]
      by_cases hzn : z≤n+1
      · rw [Nat.min_eq_right (show z-1≤n by omega),Nat.min_eq_right hzn]
        omega
      · rw [Nat.min_eq_left (show n≤z-1 by omega),Nat.min_eq_left (show n+1≤z by omega)]
        omega

theorem rankRev_decode (n r : Nat) (hr : r<fac n) :
    rankRev (decodeRev n r)=r := by
  induction n generalizing r with
  | zero => simp [fac] at hr; simp [decodeRev,rankRev]; omega
  | succ n ih =>
    let c := r%(n+1)
    have hc : c<n+1 := Nat.mod_lt _ (by omega)
    have hq : r/(n+1)<fac n := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<n+1)).mpr
      simpa [fac] using hr
    change rankRev ((decodeRev n (r/(n+1))).map (shiftRank c)) *
      (((decodeRev n (r/(n+1))).map (shiftRank c)).length+1) +
      countLess ((decodeRev n (r/(n+1))).map (shiftRank c)) c = r
    rw [rankRev_shift, List.length_map, decodeRev_length,ih _ hq,
      countLess_shift_cut]
    simp only [Nat.le_refl,if_true]
    rw [countLess_decode _ _ _ hq,Nat.min_eq_right (show c≤n by omega)]
    have h := Nat.mod_add_div r (n+1)
    change c+(n+1)*(r/(n+1))=r at h
    rw [Nat.mul_comm (r/(n+1)) (n+1),Nat.add_comm]
    exact h

theorem eraseAt_length (xs : List Nat) (j : Nat) (hj : j<xs.length) :
    (eraseAt xs j).length+1=xs.length := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have h := ih j (by simpa using hj)
      simp only [eraseAt,List.length_cons]
      omega

theorem countLess_erase (xs : List Nat) (x j : Nat) (hj : j<xs.length) :
    countLess (eraseAt xs j) x+(if atNat xs j<x then 1 else 0)=countLess xs x := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero =>
      by_cases ha : a<x <;> simp [eraseAt,atNat,countLess,ha] <;> omega
    | succ j =>
      have h := ih j (by simpa using hj)
      by_cases ha : a<x <;> by_cases hb : atNat as j<x <;>
        simp [eraseAt,atNat,countLess,ha,hb] at h ⊢ <;> omega

def extendCodes (x len cnt : Nat) : List Nat → List Nat → List Nat
  | y::ys,d::ds =>
      (d*len + (cnt-(if y<x then 1 else 0))) :: extendCodes x len cnt ys ds
  | _,_ => []

def deletionCodes : List Nat → List Nat
  | [] => []
  | x::xs =>
    rankRev xs :: extendCodes x xs.length (countLess xs x) xs (deletionCodes xs)

theorem extendCodes_length (x len cnt : Nat) (ys ds : List Nat)
    (h : ys.length=ds.length) : (extendCodes x len cnt ys ds).length=ys.length := by
  induction ys generalizing ds with
  | nil => rfl
  | cons y ys ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      have hh := ih ds (by simpa using h)
      simp [extendCodes,hh]

theorem deletionCodes_length (xs : List Nat) :
    (deletionCodes xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [deletionCodes,List.length_cons]
    rw [extendCodes_length _ _ _ _ _ ih.symm]

theorem extendCodes_at (x len cnt : Nat) (ys ds : List Nat)
    (j : Nat) (hy : j<ys.length) (hd : j<ds.length) :
    atNat (extendCodes x len cnt ys ds) j =
      atNat ds j*len+(cnt-(if atNat ys j<x then 1 else 0)) := by
  induction ys generalizing ds j with
  | nil => simp at hy
  | cons y ys ih =>
    cases ds with
    | nil => simp at hd
    | cons d ds =>
      cases j with
      | zero => rfl
      | succ j => exact ih ds j (by simpa using hy) (by simpa using hd)

theorem deletionCodes_correct (xs : List Nat) (j : Nat) (hj : j<xs.length) :
    atNat (deletionCodes xs) j=rankRev (eraseAt xs j) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hj' : j<xs.length := by simpa using hj
      have hd : j<(deletionCodes xs).length := by rwa [deletionCodes_length]
      simp only [deletionCodes,atNat,eraseAt]
      rw [extendCodes_at _ _ _ _ _ _ hj' hd,ih j hj']
      simp only [rankRev]
      rw [eraseAt_length _ _ hj']
      have hh := countLess_erase xs x j hj'
      congr 1
      omega

inductive Trie (α : Type) where
  | leaf (value : α)
  | fork (lo hi : Trie α)

def trieGet {α : Type} : Trie α → Nat → Nat → α
  | .leaf a, _, _ => a
  | .fork lo hi, d, i =>
    let half := 2^(d-1)
    if i<half then trieGet lo (d-1) i else trieGet hi (d-1) (i-half)

abbrev Cuts := Nat × Nat
abbrev Match := Bool × Bool

/-- (lo,hi): decreasing match exists for z<lo; increasing for hi≤z. -/
def matchFromCuts (k : Nat) (table : Nat → Cuts) (r : Nat) : Match :=
  if k=0 then (true,true) else
    let c := table (r/(2*k))
    let z := r%(2*k)
    (decide (c.2≤z),decide (z<c.1))

def cutsFor (w : Nat) (prev : Nat → Match) (p ds : List Nat) : Cuts :=
  (p.zip ds).foldl (fun c a =>
    let b := prev a.2
    (if b.2 then max c.1 (a.1+1) else c.1,
     if b.1 then min c.2 (a.1+1) else c.2)) (0,w)

def computeCuts (w : Nat) (prev : Nat → Match) (r : Nat) : Cuts :=
  let p := decodeRev (w-1) r
  cutsFor w prev p (deletionCodes p)

/-- Exact recursive matching computation, no certificate tables. -/
def exactCuts : Nat → Nat → Cuts
  | 0,_ => (0,0)
  | k+1,r => computeCuts (2*(k+1))
      (fun a => matchFromCuts k (fun b => exactCuts k b) a) r

def exactMatch (k : Nat) : Nat → Match := matchFromCuts k (exactCuts k)

def checkedTable (k d : Nat) (tree : Trie Cuts) (r : Nat) : Cuts :=
  if r<fac (2*k-1) then trieGet tree d r else exactCuts k r

/-- Parallel edges are retained: each admissible last rank contributes
    exactly one standardized window, even when successors coincide. -/
def successors (k : Nat) (prev : Nat → Match) (r : Nat) : List Nat :=
  let w := 2*k
  let p := decodeRev (w-1) r
  let ds := deletionCodes p
  let c := cutsFor w prev p ds
  let q := atNat ds (w-2)
  let a := atNat p (w-2)
  (List.range (c.2-c.1)).map (fun d =>
    let z := c.1+d
    q*(w-1)+(z-(if a<z then 1 else 0)))

def coeff : List Nat → Nat → Nat
  | [],_ => 0
  | a::_,0 => a
  | _::as,d+1 => coeff as d

def addPoly : List Nat → List Nat → List Nat
  | [],q => q
  | p,[] => p
  | a::as,b::bs => (a+b)::addPoly as bs

def sumPolys : List (List Nat) → List Nat
  | [] => []
  | p::ps => addPoly p (sumPolys ps)

theorem coeff_add (p q : List Nat) (d : Nat) :
    coeff (addPoly p q) d=coeff p d+coeff q d := by
  induction p generalizing q d with
  | nil => simp [addPoly,coeff]
  | cons a as ih =>
    cases q with
    | nil => simp [addPoly,coeff]
    | cons b bs =>
      cases d with
      | zero => rfl
      | succ d => exact ih bs d

theorem coeff_sum (ps : List (List Nat)) (d : Nat) :
    coeff (sumPolys ps) d=(ps.map (fun p => coeff p d)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [sumPolys,coeff_add,ih]

def walkCount (next : Nat → List Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | d+1,r => ((next r).map (fun q => walkCount next d q)).sum

theorem polynomial_sound (next : Nat → List Nat) (poly : Nat → List Nat) (v : Nat)
    (hclosed : ∀ r, r<v → ∀ q∈next r, q<v)
    (hrec : ∀ r, r<v → poly r=1::sumPolys ((next r).map poly)) :
    ∀ d r, r<v → coeff (poly r) d=walkCount next d r := by
  intro d
  induction d with
  | zero =>
    intro r hr
    rw [hrec r hr]
    rfl
  | succ d ih =>
    intro r hr
    rw [hrec r hr]
    change coeff (sumPolys ((next r).map poly)) d =
      ((next r).map (fun q => walkCount next d q)).sum
    rw [coeff_sum]
    apply congrArg List.sum
    have hmap : ∀ qs : List Nat, (∀ q∈qs,q<v) →
        (qs.map poly).map (fun p => coeff p d) =
          qs.map (fun q => walkCount next d q) := by
      intro qs
      induction qs with
      | nil => simp
      | cons q qs hi =>
        intro hq
        simp only [List.map_cons]
        rw [ih q (hq q (by simp)),hi (fun a ha => hq a (by simp [ha]))]
    exact hmap (next r) (hclosed r hr)

structure Stats where
  ok : Bool
  edges : Nat
  walks : Nat
  depth : Nat
  deriving DecidableEq, Repr

def zeroStats : Stats := ⟨true,0,0,0⟩

def mergeStats (a b : Stats) : Stats :=
  ⟨a.ok && b.ok,a.edges+b.edges,a.walks+b.walks,max a.depth b.depth⟩

theorem merge_assoc (a b c : Stats) :
    mergeStats (mergeStats a b) c=mergeStats a (mergeStats b c) := by
  cases a; cases b; cases c
  simp [mergeStats,Bool.and_assoc,Nat.add_assoc,Nat.max_assoc]

theorem merge_zero_left (a : Stats) : mergeStats zeroStats a=a := by
  cases a
  simp [mergeStats,zeroStats]

theorem merge_zero_right (a : Stats) : mergeStats a zeroStats=a := by
  cases a
  simp [mergeStats,zeroStats]

def statsRange (f : Nat → Stats) : Nat → Nat → Stats
  | 0,_ => zeroStats
  | n+1,s => mergeStats (statsRange f n s) (f (s+n))

theorem statsRange_append (f : Nat → Stats) (a b s : Nat) :
    statsRange f (a+b) s=mergeStats (statsRange f a s) (statsRange f b (s+a)) := by
  induction b with
  | zero => simp [statsRange,merge_zero_right]
  | succ b ih =>
    change mergeStats (statsRange f (a+b) s) (f (s+(a+b))) =
      mergeStats (statsRange f a s) (mergeStats (statsRange f b (s+a)) (f (s+a+b)))
    rw [ih,merge_assoc,Nat.add_assoc]

theorem stats_join {f : Nat → Stats} {a b s : Nat} {u v : Stats}
    (h₁ : statsRange f a s=u) (h₂ : statsRange f b (s+a)=v) :
    statsRange f (a+b) s=mergeStats u v := by
  rw [statsRange_append,h₁,h₂]

theorem statsRange_ok {f : Nat → Stats} {n s i : Nat}
    (h : (statsRange f n s).ok=true) (hi : s≤i) (hj : i<s+n) : (f i).ok=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [statsRange,mergeStats,Bool.and_eq_true] at h
    by_cases he : i=s+n
    · simpa [he] using h.2
    · exact ih h.1 (by omega)

def sumFrom (f : Nat → Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,s => sumFrom f n s + f (s+n)

def maxFrom (f : Nat → Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,s => max (maxFrom f n s) (f (s+n))

theorem sumFrom_congr {f g : Nat → Nat} {n s : Nat}
    (h : ∀ i, s≤i → i<s+n → f i=g i) : sumFrom f n s=sumFrom g n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFrom]
    rw [ih (fun i hi hj => h i hi (by omega)),h (s+n) (by omega) (by omega)]

theorem range_edges (f : Nat → Stats) (n s : Nat) :
    (statsRange f n s).edges=sumFrom (fun r => (f r).edges) n s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [statsRange,mergeStats,sumFrom,ih]

theorem range_walks (f : Nat → Stats) (n s : Nat) :
    (statsRange f n s).walks=sumFrom (fun r => (f r).walks) n s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [statsRange,mergeStats,sumFrom,ih]

theorem range_depth (f : Nat → Stats) (n s : Nat) :
    (statsRange f n s).depth=maxFrom (fun r => (f r).depth) n s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [statsRange,mergeStats,maxFrom,ih]

def cutRow (w : Nat) (prev : Nat → Match) (tab : Nat → Cuts) (r : Nat) : Stats :=
  ⟨decide (tab r=computeCuts w prev r),0,0,0⟩

theorem cutTable_sound (k d : Nat) (tree : Trie Cuts) (prev : Nat → Match)
    (hp : prev=exactMatch k)
    (h : (statsRange (cutRow (2*(k+1)) prev (trieGet tree d))
      (fac (2*(k+1)-1)) 0).ok=true) :
    checkedTable (k+1) d tree=exactCuts (k+1) := by
  subst prev
  funext r
  by_cases hr : r<fac (2*(k+1)-1)
  · have hh := statsRange_ok h (i:=r) (by omega) (by omega)
    have he : trieGet tree d r=computeCuts (2*(k+1)) (exactMatch k) r :=
      of_decide_eq_true hh
    simp only [checkedTable,hr,if_true]
    exact he
  · simp [checkedTable,hr]

def rowStats (v l : Nat) (next : Nat → List Nat) (poly : Nat → List Nat) (r : Nat) : Stats :=
  let qs := next r
  let p := poly r
  ⟨qs.all (fun q => decide (q<v)) &&
    decide (p=1::sumPolys (qs.map poly)) &&
    decide (0<coeff p (p.length-1)),
    qs.length,coeff p l,p.length-1⟩

theorem certified_counts (v l e w d : Nat) (next : Nat → List Nat) (poly : Nat → List Nat)
    (h : statsRange (rowStats v l next poly) v 0=⟨true,e,w,d⟩) :
    sumFrom (fun r => (next r).length) v 0=e ∧
    sumFrom (walkCount next l) v 0=w ∧
    ∀ z r, r<v → coeff (poly r) z=walkCount next z r := by
  have hok : (statsRange (rowStats v l next poly) v 0).ok=true := by rw [h]
  have local' : ∀ r, r<v →
      (next r).all (fun q => decide (q<v))=true ∧
      poly r=1::sumPolys ((next r).map poly) := by
    intro r hr
    have hh := statsRange_ok hok (i:=r) (by omega) (by omega)
    change ((next r).all (fun q => decide (q<v)) &&
      decide (poly r=1::sumPolys ((next r).map poly)) &&
      decide (0<coeff (poly r) ((poly r).length-1)))=true at hh
    simp only [Bool.and_eq_true] at hh
    exact ⟨hh.1.1,of_decide_eq_true hh.1.2⟩
  have hp := polynomial_sound next poly v
    (fun r hr q hq => of_decide_eq_true (List.all_eq_true.mp (local' r hr).1 q hq))
    (fun r hr => (local' r hr).2)
  refine ⟨?_,?_,hp⟩
  · have he := range_edges (rowStats v l next poly) v 0
    rw [h] at he
    exact he.symm
  · have hw := range_walks (rowStats v l next poly) v 0
    rw [h] at hw
    have hc : sumFrom (fun r => coeff (poly r) l) v 0=sumFrom (walkCount next l) v 0 :=
      sumFrom_congr (fun r _ hr => hp l r (by omega))
    exact hc.symm.trans hw.symm

#print axioms rankRev_bound
#print axioms rankRev_decode
#print axioms deletionCodes_correct
#print axioms cutTable_sound
#print axioms polynomial_sound
#print axioms stats_join
#print axioms certified_counts
end Nightfall.Shuffle.Graph
