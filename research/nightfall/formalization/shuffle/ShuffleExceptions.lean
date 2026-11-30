import ShufflePair

set_option autoImplicit false
namespace Nightfall.Shuffle

theorem allN_intro {n : Nat} {f : Nat → Bool}
    (h : ∀ i, i<n → f i=true) : allN n f=true := by
  unfold allN
  apply List.all_eq_true.mpr
  intro i hi
  exact h i (List.mem_range.mp hi)

def RelTable (rows : List Nat) (a b : Nat) : Bool :=
  (rows[a]?.getD 0).testBit b

def directWindows (w : Nat) (ws : List (List Nat)) (a b : Nat) : Bool :=
  anyN ws.length (fun s =>
    decide (s≤a ∧ a<s+w ∧ s≤b ∧ b<s+w) &&
    decide (((ws[s]?.getD [])[a-s]?.getD 0) < ((ws[s]?.getD [])[b-s]?.getD 0)))

def BComparison (n : Nat) (r : Nat → Nat → Bool) : Comparison n :=
  fun i j => r i.val j.val=true

def enclosesCheck (n : Nat) (direct r : Nat → Nat → Bool) : Bool :=
  allN n (fun i => allN n (fun j => if direct i j then r i j else true)) &&
  allN n (fun i => !r i i) &&
  allN n (fun i => allN n (fun j => allN n (fun l =>
    if r i j && r j l then r i l else true)))

theorem checked_encloses {n : Nat} {direct r : Nat → Nat → Bool}
    (h : enclosesCheck n direct r=true) :
    (∀ i j : Fin n, Closure (BComparison n direct) i j → r i.val j.val=true) ∧
    (∀ i j : Fin n, r i.val j.val=true → r j.val i.val=false) := by
  unfold enclosesCheck at h
  simp only [Bool.and_eq_true] at h
  have trans : ∀ i j l : Fin n, r i.val j.val=true → r j.val l.val=true →
      r i.val l.val=true := by
    intro i j l hi hj
    have h₀ := allN_at (allN_at (allN_at h.2 i.isLt) j.isLt) l.isLt
    simpa [hi,hj] using h₀
  constructor
  · intro i j hc
    induction hc with
    | @edge a b he =>
      have hh := allN_at (allN_at h.1.1 a.isLt) b.isLt
      change direct a.val b.val=true at he
      simpa [he] using hh
    | trans _ _ ih ih' => exact trans _ _ _ ih ih'
  · intro i j hi
    cases he : r j.val i.val
    · rfl
    · have hh := trans i j i hi he
      have hn := allN_at h.1.2 i.isLt
      simp [hh] at hn

def RelPartition {n k t : Nat} (r : Nat → Nat → Bool) (p : Partition n k t) : Prop :=
  (∀ a i j, i.val<j.val →
    (r (p.block a i).val (p.block a j).val ||
      r (p.block a j).val (p.block a i).val)=true) ∧
  (∀ a b i j, i.val<j.val →
    r (p.block a i).val (p.block a j).val =
      r (p.block b i).val (p.block b j).val)

theorem forced_rel_partition {n k t : Nat} {direct r : Nat → Nat → Bool}
    (h : enclosesCheck n direct r=true) (p : Partition n k t)
    (pat : Fin t → Nat) (hi : ∀ i j, pat i=pat j → i=j)
    (hf : ForcedPattern (Closure (BComparison n direct)) p pat) :
    RelPartition r p := by
  obtain ⟨incl,anti⟩ := checked_encloses h
  have he : ∀ a i j, i.val<j.val →
      (r (p.block a i).val (p.block a j).val=true ↔ pat i<pat j) := by
    intro a i j hij
    constructor
    · intro hr
      by_cases ht : pat i<pat j
      · exact ht
      · have hn : pat i≠pat j := by
          intro hh
          have heq := hi i j hh
          have hv := congrArg Fin.val heq
          omega
        have hgt : pat j<pat i := by omega
        have hrev := incl _ _ (hf a j i hgt)
        have hfalse := anti _ _ hr
        rw [hrev] at hfalse
        contradiction
    · intro hh
      exact incl _ _ (hf a i j hh)
  constructor
  · intro a i j hij
    by_cases ht : pat i<pat j
    · simp [(he a i j hij).mpr ht]
    · have hn : pat i≠pat j := by
        intro hh
        have heq := hi i j hh
        have hv := congrArg Fin.val heq
        omega
      have hgt : pat j<pat i := by omega
      have hr := incl _ _ (hf a j i hgt)
      simp [hr]
  · intro a b i j hij
    have hh := (he a i j hij).trans (he b i j hij).symm
    cases ha : r (p.block a i).val (p.block a j).val <;>
      cases hb : r (p.block b i).val (p.block b j).val <;> simp_all

def allowedProfile (t : Nat) (r : Nat → Nat → Bool) (xs : List Nat) : Bool :=
  allN t (fun i => allN t (fun j =>
    if i<j then r (xs[i]?.getD 0) (xs[j]?.getD 0) ||
      r (xs[j]?.getD 0) (xs[i]?.getD 0) else true))

def relProfileTest (k t : Nat) (r : Nat → Nat → Bool)
    (tree : DualTree) (xs : List Nat) : Bool :=
  !allowedProfile t r xs || profileTest k t r tree xs

def relWindowCheck (n k t s : Nat) (r : Nat → Nat → Bool)
    (tree : DualTree) : Bool :=
  allDual (fun w => decide (0<windowTotal n k t s id w)) tree &&
    checkProfiles id (s+k*t) (relProfileTest k t r tree) t s []

theorem rel_common_signature {n k t : Nat} {r : Nat → Nat → Bool}
    (p : Partition n k t) (hp : RelPartition r p) (a b : Fin k) :
    signature r t (blockLabels p id a)=signature r t (blockLabels p id b) := by
  unfold signature signatureFn
  apply congrArg List.flatten
  apply congrArg (fun f : Fin t → List Bool => List.ofFn f)
  funext i
  apply congrArg (fun f : Fin t → Bool => List.ofFn f)
  funext j
  by_cases hij : i.val<j.val
  · simp only [if_pos hij,blockLabels_get,id_eq]
    exact hp.2 a b i j hij
  · simp [hij]

theorem rel_allowed {n k t : Nat} {r : Nat → Nat → Bool}
    (p : Partition n k t) (hp : RelPartition r p) (a : Fin k) :
    allowedProfile t r (blockLabels p id a)=true := by
  unfold allowedProfile
  apply allN_intro
  intro i hi
  apply allN_intro
  intro j hj
  by_cases hij : i<j
  · rw [if_pos hij]
    have hh := hp.1 a ⟨i,hi⟩ ⟨j,hj⟩ hij
    have hi' := blockLabels_get p id a ⟨i,hi⟩
    have hj' := blockLabels_get p id a ⟨j,hj⟩
    simp only [hi',hj',id_eq]
    exact hh
  · simp [hij]

theorem relation_dual_sound {n k t : Nat} (hk : 0<k)
    (p : Partition n k t) (r : Nat → Nat → Bool) (tree : DualTree)
    (h : relWindowCheck n k t p.start r tree=true) (hp : RelPartition r p) : False := by
  simp only [relWindowCheck,Bool.and_eq_true] at h
  let a0 : Fin k := ⟨0,hk⟩
  let sig := signature r t (blockLabels p id a0)
  let w := dualLookup sig tree
  have hpos : 0<windowTotal n k t p.start id w :=
    of_decide_eq_true (allDual_lookup _ sig tree h.1)
  have hnonpos : ∀ a : Fin k, isum t (fun i => weightAt w (p.block a i).val)≤0 := by
    intro a
    let inds := List.ofFn (fun i : Fin t => (p.block a i).val)
    have hlen : inds.length=t := by simp [inds]
    have hord : inds.Pairwise (fun i j => i<j) :=
      pairwise_ofFn_increasing _ (p.ordered a)
    have hbounds : ∀ q ∈ inds, p.start≤q ∧ q<p.start+k*t := by
      intro q hq
      have he : ∃ i : Fin t, (p.block a i).val=q := by simpa [inds] using hq
      obtain ⟨i,rfl⟩ := he
      exact (p.covers (p.block a i)).mpr ⟨a,i,rfl⟩
    have hcheck : checkProfiles id (p.start+k*t) (relProfileTest k t r tree)
        inds.length p.start []=true := by rw [hlen]; exact h.2
    have ht := checkProfiles_sound id (p.start+k*t) (relProfileTest k t r tree)
      inds p.start [] hord hbounds hcheck
    have ht' : relProfileTest k t r tree (blockLabels p id a)=true := by
      simpa [inds,blockLabels] using ht
    have ha := rel_allowed p hp a
    unfold relProfileTest at ht'
    simp [ha] at ht'
    have hh : profileWeight (dualLookup (signature r t (blockLabels p id a)) tree)
        (blockLabels p id a)≤0 := of_decide_eq_true ht'
    have hs : signature r t (blockLabels p id a)=sig :=
      rel_common_signature p hp a a0
    rw [hs] at hh
    rw [← isum_ofFn]
    unfold profileWeight blockLabels at hh
    rw [map_ofFn_eq] at hh
    exact hh
  have hsum := isum_nonpos _ hnonpos
  rw [partition_isum p (fun q => weightAt w q.val)] at hsum
  have hbad : windowTotal n k t p.start id w≤0 := hsum
  omega

theorem noForcedTriple {n : Nat} {direct r : Nat → Nat → Bool}
    (h : enclosesCheck n direct r=true)
    (checks : ∀ s, s+15≤n → ∃ tree, relWindowCheck n 5 3 s r tree=true) :
    ¬ ∃ p : Partition n 5 3, ∃ pat : Fin 3 → Nat,
      (∀ i j, pat i=pat j → i=j) ∧ ForcedPattern (Closure (BComparison n direct)) p pat := by
  rintro ⟨p,pat,hi,hf⟩
  obtain ⟨tree,hc⟩ := checks p.start p.fits
  exact relation_dual_sound (by decide) p r tree hc (forced_rel_partition h p pat hi hf)

def pathCheck (n : Nat) (r : Nat → Nat → Bool) (b : Nat) :
    Nat → List Nat → Bool
  | _, [] => false
  | a, j::js => decide (j<n) && r a j &&
      (if js.isEmpty then decide (j=b) else pathCheck n r b j js)

theorem pathCheck_closure {n : Nat} {r : Nat → Nat → Bool}
    (a b : Fin n) (xs : List Nat)
    (h : pathCheck n r b.val a.val xs=true) :
    Closure (BComparison n r) a b := by
  induction xs generalizing a with
  | nil => simp [pathCheck] at h
  | cons j js ih =>
    simp only [pathCheck,Bool.and_eq_true] at h
    have hj : j<n := of_decide_eq_true h.1.1
    let q : Fin n := ⟨j,hj⟩
    have he : Closure (BComparison n r) a q := Closure.edge h.1.2
    cases js with
    | nil =>
      have hv : j=b.val := by simpa using h.2
      have hq : q=b := Fin.ext hv
      simpa [hq] using he
    | cons u us =>
      have hc : pathCheck n r b.val q.val (u::us)=true := by simpa using h.2
      exact Closure.trans he (ih q hc)

structure PathRecord where
  start : Nat
  finish : Nat
  steps : List Nat

def pathRel (ps : List PathRecord) (a b : Nat) : Bool :=
  ps.any (fun p => decide (p.start=a ∧ p.finish=b))

def pathsCheck (n : Nat) (r : Nat → Nat → Bool) (ps : List PathRecord) : Bool :=
  ps.all (fun p => pathCheck n r p.finish p.start p.steps)

theorem paths_sound {n : Nat} {r : Nat → Nat → Bool}
    (ps : List PathRecord) (h : pathsCheck n r ps=true) :
    ∀ a b : Fin n, pathRel ps a.val b.val=true → Closure (BComparison n r) a b := by
  intro a b hp
  unfold pathRel at hp
  obtain ⟨p,hm,he⟩ := List.any_eq_true.mp hp
  have hh : p.start=a.val ∧ p.finish=b.val := of_decide_eq_true he
  have hc := List.all_eq_true.mp h p hm
  rw [hh.1,hh.2] at hc
  exact pathCheck_closure a b p.steps hc

theorem quadruple_from_paths {n : Nat} {r : Nat → Nat → Bool}
    (ps : List PathRecord) (cert : RawCertificate)
    (ht : cert.order=4) (hp : pathsCheck n r ps=true)
    (hc : rawCheck n 5 cert (pathRel ps)=true)
    (x : Word n) (hx : Realizes (BComparison n r) x) :
    ShuffleOfOrder 5 4 x := by
  have hs : BoolRelSound (pathRel ps) x := by
    intro a b hab
    exact closure_sound hx a b (paths_sound ps hp a b hab)
  have hh := rawCheck_order_sound hs hc
  rw [ht] at hh
  exact hh

#print axioms checked_encloses
#print axioms forced_rel_partition
#print axioms relation_dual_sound
#print axioms noForcedTriple
#print axioms paths_sound
#print axioms quadruple_from_paths
end Nightfall.Shuffle
