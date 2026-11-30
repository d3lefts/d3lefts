import ShuffleBoolean

set_option autoImplicit false
namespace Nightfall.Shuffle

/- Integer dual exact-cover certificates. All verification is by reduction
   and the following general soundness proof, not by trusting LP output. -/

def isum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + isum n (fun i => f i.succ)

theorem isum_congr {n : Nat} {f g : Fin n → Int}
    (h : ∀ i, f i = g i) : isum n f = isum n g :=
  congrArg (isum n) (funext h)

theorem isum_zero {n : Nat} (f : Fin n → Int)
    (h : ∀ i, f i = 0) : isum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := ih (fun i : Fin n => f i.succ) (fun i => h i.succ)
    change f 0 + isum n (fun i => f i.succ) = 0
    rw [h 0, hh]
    rfl

theorem isum_nonpos {n : Nat} (f : Fin n → Int)
    (h : ∀ i, f i ≤ 0) : isum n f ≤ 0 := by
  induction n with
  | zero => change (0 : Int) ≤ 0; omega
  | succ n ih =>
    have hh := ih (fun i : Fin n => f i.succ) (fun i => h i.succ)
    have h0 := h 0
    change f 0 + isum n (fun i => f i.succ) ≤ 0
    omega

theorem isum_add {n : Nat} (f g : Fin n → Int) :
    isum n (fun i => f i + g i) = isum n f + isum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := ih (fun i : Fin n => f i.succ) (fun i => g i.succ)
    change (f 0 + g 0) + isum n (fun i => f i.succ + g i.succ) =
      (f 0 + isum n (fun i => f i.succ)) + (g 0 + isum n (fun i => g i.succ))
    rw [hh]
    omega

theorem isum_single {n : Nat} (f : Fin n → Int) (i : Fin n)
    (h : ∀ j, j ≠ i → f j = 0) : isum n f = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h
      have hz := isum_zero (fun j : Fin n => f j.succ) (fun j => h j.succ (by
        intro he
        have hv := congrArg (fun z : Fin (n+1) => z.val) he
        change j.val + 1 = 0 at hv
        omega))
      change f 0 + isum n (fun j => f j.succ) = f 0
      rw [hz]
      omega
    · intro h
      have h0 : f 0 = 0 := h 0 (by
        intro he
        have hv := congrArg (fun z : Fin (n+1) => z.val) he
        change 0 = j.val + 1 at hv
        omega)
      have ht := ih (fun q : Fin n => f q.succ) j (fun q hq =>
        h q.succ (by intro he; exact hq (Fin.ext (by have hv := congrArg Fin.val he; simp at hv; omega))))
      change f 0 + isum n (fun q => f q.succ) = f j.succ
      rw [h0, ht]
      omega

theorem isum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    isum m (fun i => isum n (f i)) =
      isum n (fun j => isum m (fun i => f i j)) := by
  induction m with
  | zero =>
    change 0 = isum n (fun _ => 0)
    exact (isum_zero _ (fun _ => rfl)).symm
  | succ m ih =>
    calc
      _ = isum n (f 0) + isum m (fun i => isum n (f i.succ)) := rfl
      _ = isum n (f 0) + isum n (fun j => isum m (fun i => f i.succ j)) := by
        rw [ih (fun i => f i.succ)]
      _ = isum n (fun j => f 0 j + isum m (fun i => f i.succ j)) :=
        (isum_add _ _).symm
      _ = _ := rfl

theorem isum_ofFn {n : Nat} (f : Fin n → Int) :
    (List.ofFn f).sum = isum n f := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    rw [List.ofFn_succ]
    change f 0 + (List.ofFn (fun i : Fin n => f i.succ)).sum =
      f 0 + isum n (fun i => f i.succ)
    rw [ih]

theorem map_ofFn_eq {α β : Type} {n : Nat} (f : Fin n → α) (g : α → β) :
    (List.ofFn f).map g = List.ofFn (fun i => g (f i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, ih]

theorem pairwise_ofFn_increasing {n : Nat} (f : Fin n → Nat)
    (h : ∀ i j, i.val < j.val → f i < f j) :
    (List.ofFn f).Pairwise (fun a b => a < b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ]
    apply List.pairwise_cons.mpr
    refine ⟨?_, ?_⟩
    · intro b hb
      have he : ∃ j : Fin n, f j.succ = b := by simpa using hb
      obtain ⟨j, rfl⟩ := he
      exact h 0 j.succ (by simp)
    · apply ih
      intro i j hij
      exact h i.succ j.succ (by simpa using hij)

/-- Exact conservation of an arbitrary integer weight by an interval partition. -/
theorem partition_isum {n k t : Nat} (p : Partition n k t)
    (f : Fin n → Int) :
    isum k (fun a => isum t (fun i => f (p.block a i))) =
    isum n (fun q => if p.start ≤ q.val ∧ q.val < p.start + k*t then f q else 0) := by
  calc
    _ = isum k (fun a => isum t (fun i => isum n
          (fun q => if p.block a i = q then f q else 0))) := by
      apply isum_congr
      intro a
      apply isum_congr
      intro i
      rw [isum_single (fun q => if p.block a i = q then f q else 0) (p.block a i)]
      · simp
      · intro q hn
        simp [Ne.symm hn]
    _ = isum k (fun a => isum n (fun q => isum t
          (fun i => if p.block a i = q then f q else 0))) := by
      apply isum_congr
      intro a
      exact isum_swap _
    _ = isum n (fun q => isum k (fun a => isum t
          (fun i => if p.block a i = q then f q else 0))) := isum_swap _
    _ = _ := by
      apply isum_congr
      intro q
      by_cases hq : p.start ≤ q.val ∧ q.val < p.start + k*t
      · obtain ⟨a,i,he⟩ := (p.covers q).mp hq
        have hout : ∀ b, b ≠ a → isum t
            (fun j => if p.block b j = q then f q else 0) = 0 := by
          intro b hn
          apply isum_zero
          intro j
          have hne : p.block b j ≠ q := by
            intro hj
            exact hn (p.disjoint b a j i (hj.trans he.symm)).1
          simp [hne]
        have hin : ∀ j, j ≠ i → (if p.block a j = q then f q else 0) = 0 := by
          intro j hn
          have hne : p.block a j ≠ q := by
            intro hj
            exact hn (p.disjoint a a j i (hj.trans he.symm)).2
          simp [hne]
        rw [isum_single _ a hout, isum_single _ i hin]
        simp [he,hq]
      · have hn : ∀ a i, p.block a i ≠ q := by
          intro a i he
          exact hq ((p.covers q).mpr ⟨a,i,he⟩)
        rw [if_neg hq]
        apply isum_zero
        intro a
        apply isum_zero
        intro i
        simp [hn a i]

/- Canonical subsequence enumeration. From a run of equal cell labels, only
   its first available position need be tried. The proof works even if a
   label reappears later, because extra branches do not threaten soundness. -/
def firstInRun (labels : Nat → Nat) (start i : Nat) : Bool :=
  decide (i = start ∨ labels (i-1) ≠ labels i)

theorem earlier_choice_aux (labels : Nat → Nat) (start d : Nat) :
    ∃ j, start ≤ j ∧ j ≤ start+d ∧ labels j = labels (start+d) ∧
      firstInRun labels start j = true := by
  induction d with
  | zero =>
    refine ⟨start,Nat.le_refl _,by omega,by simp,?_⟩
    simp [firstInRun]
  | succ d ih =>
    by_cases he : labels (start+d) = labels (start+(d+1))
    · obtain ⟨j,hj,hj',hl,hc⟩ := ih
      exact ⟨j,hj,by omega,hl.trans he,hc⟩
    · refine ⟨start+(d+1),by omega,Nat.le_refl _,rfl,?_⟩
      unfold firstInRun
      apply decide_eq_true
      right
      have hidx : start+(d+1)-1 = start+d := by omega
      rw [hidx]
      exact he

theorem earlier_choice (labels : Nat → Nat) {start i : Nat} (hs : start ≤ i) :
    ∃ j, start ≤ j ∧ j ≤ i ∧ labels j = labels i ∧ firstInRun labels start j = true := by
  have hh := earlier_choice_aux labels start (i-start)
  have he : start+(i-start)=i := by omega
  simpa only [he] using hh

def checkProfiles (labels : Nat → Nat) (stop : Nat) (test : List Nat → Bool) :
    Nat → Nat → List Nat → Bool
  | 0, _, rev => test rev.reverse
  | t+1, start, rev =>
    allN (stop-start) (fun d =>
      let i := start+d
      if firstInRun labels start i then
        checkProfiles labels stop test t (i+1) (labels i::rev)
      else true)

/-- Every ordered choice of positions is represented by a checked profile.
    Moving the first selected position left within its equal-label run only
    enlarges the available suffix. -/
theorem checkProfiles_sound (labels : Nat → Nat) (stop : Nat)
    (test : List Nat → Bool) (indices : List Nat) (start : Nat) (rev : List Nat)
    (ord : indices.Pairwise (fun a b => a < b))
    (bounds : ∀ i ∈ indices, start ≤ i ∧ i < stop)
    (h : checkProfiles labels stop test indices.length start rev = true) :
    test (rev.reverse ++ indices.map labels) = true := by
  induction indices generalizing start rev with
  | nil => simpa [checkProfiles] using h
  | cons i is ih =>
    have hi := bounds i (by simp)
    obtain ⟨j,hj,hji,he,hfirst⟩ := earlier_choice labels hi.1
    have hd : j-start < stop-start := by omega
    have hidx : start+(j-start)=j := by omega
    change allN (stop-start) (fun d =>
      if firstInRun labels start (start+d) then
        checkProfiles labels stop test is.length (start+d+1) (labels (start+d)::rev)
      else true) = true at h
    have hs : checkProfiles labels stop test is.length (j+1) (labels j::rev)=true := by
      have hh := allN_at h hd
      simpa only [hidx,hfirst,if_true] using hh
    have ht : ∀ q ∈ is, j+1 ≤ q ∧ q < stop := by
      intro q hq
      have hlt := (List.pairwise_cons.mp ord).1 q hq
      have hq' := bounds q (List.mem_cons.mpr (Or.inr hq))
      exact ⟨by omega,hq'.2⟩
    have hresult := ih (j+1) (labels j::rev) (List.pairwise_cons.mp ord).2 ht hs
    simpa [List.reverse_cons,List.append_assoc,he] using hresult

/-- A small decision tree assigns an integer dual vector to each pattern.
    Unused bit patterns may take any leaf; every actual profile is checked. -/
inductive DualTree where
  | leaf (weights : List Int)
  | node (bit : Nat) (zero one : DualTree)

def dualLookup (sig : List Bool) : DualTree → List Int
  | .leaf w => w
  | .node b z o => if sig[b]?.getD false then dualLookup sig o else dualLookup sig z

def allDual (test : List Int → Bool) : DualTree → Bool
  | .leaf w => test w
  | .node _ z o => allDual test z && allDual test o

theorem allDual_lookup (test : List Int → Bool) (sig : List Bool) (tree : DualTree)
    (h : allDual test tree = true) : test (dualLookup sig tree) = true := by
  induction tree with
  | leaf w => exact h
  | node b z o iz io =>
    simp only [allDual,Bool.and_eq_true] at h
    unfold dualLookup
    split
    · exact io h.2
    · exact iz h.1

def weightAt (w : List Int) (label : Nat) : Int := w[label]?.getD 0

def profileWeight (w : List Int) (xs : List Nat) : Int :=
  (xs.map (weightAt w)).sum

def signatureFn (cmp : Nat → Nat → Bool) (t : Nat) (f : Fin t → Nat) : List Bool :=
  (List.ofFn (fun i : Fin t => List.ofFn (fun j : Fin t =>
    if i.val < j.val then cmp (f i) (f j) else false))).flatten

def signature (cmp : Nat → Nat → Bool) (t : Nat) (xs : List Nat) : List Bool :=
  signatureFn cmp t (fun i => xs[i.val]?.getD 0)

def LabelsAgree {n : Nat} (x : Word n) (labels : Nat → Nat)
    (cmp : Nat → Nat → Bool) : Prop :=
  ∀ i j : Fin n, i.val < j.val →
    (cmp (labels i.val) (labels j.val) = true ↔ x i < x j)

def blockLabels {n k t : Nat} (p : Partition n k t) (labels : Nat → Nat)
    (a : Fin k) : List Nat :=
  List.ofFn (fun i => labels (p.block a i).val)

theorem blockLabels_get {n k t : Nat} (p : Partition n k t) (labels : Nat → Nat)
    (a : Fin k) (i : Fin t) :
    (blockLabels p labels a)[i.val]?.getD 0 = labels (p.block a i).val := by
  simp [blockLabels]

theorem common_signature {n k t : Nat} {x : Word n} (p : Partition n k t)
    (labels : Nat → Nat) (cmp : Nat → Nat → Bool)
    (agree : LabelsAgree x labels cmp) (common : CommonPattern p x)
    (a b : Fin k) :
    signature cmp t (blockLabels p labels a) =
      signature cmp t (blockLabels p labels b) := by
  unfold signature signatureFn
  apply congrArg List.flatten
  apply congrArg (fun f : Fin t → List Bool => List.ofFn f)
  funext i
  apply congrArg (fun f : Fin t → Bool => List.ofFn f)
  funext j
  by_cases hij : i.val < j.val
  · simp only [if_pos hij, blockLabels_get]
    have ha := agree (p.block a i) (p.block a j) (p.ordered a i j hij)
    have hb := agree (p.block b i) (p.block b j) (p.ordered b i j hij)
    have he := ha.trans ((common a b i j).trans hb.symm)
    cases ea : cmp (labels (p.block a i).val) (labels (p.block a j).val) <;>
      cases eb : cmp (labels (p.block b i).val) (labels (p.block b j).val) <;>
      simp_all
  · simp [hij]

def windowTotal (n k t start : Nat) (labels : Nat → Nat) (w : List Int) : Int :=
  isum n (fun q => if start ≤ q.val ∧ q.val < start+k*t then weightAt w (labels q.val) else 0)

def profileTest (k t : Nat) (cmp : Nat → Nat → Bool) (tree : DualTree)
    (xs : List Nat) : Bool :=
  decide (profileWeight (dualLookup (signature cmp t xs) tree) xs ≤ 0)

def windowCheck (n k t start : Nat) (labels : Nat → Nat) (cmp : Nat → Nat → Bool)
    (tree : DualTree) : Bool :=
  allDual (fun w => decide (0 < windowTotal n k t start labels w)) tree &&
    checkProfiles labels (start+k*t) (profileTest k t cmp tree) t start []

/-- A positive total weight and nonpositive weight on each common-pattern
    block rule out every exact cover. No LP feasibility assertion is trusted. -/
theorem window_dual_sound {n k t : Nat} {x : Word n} (hk : 0 < k)
    (p : Partition n k t) (labels : Nat → Nat) (cmp : Nat → Nat → Bool)
    (tree : DualTree) (agree : LabelsAgree x labels cmp)
    (h : windowCheck n k t p.start labels cmp tree = true)
    (common : CommonPattern p x) : False := by
  simp only [windowCheck,Bool.and_eq_true] at h
  let a0 : Fin k := ⟨0,hk⟩
  let sig := signature cmp t (blockLabels p labels a0)
  let w := dualLookup sig tree
  have hpos : 0 < windowTotal n k t p.start labels w :=
    of_decide_eq_true (allDual_lookup _ sig tree h.1)
  have hnonpos : ∀ a : Fin k, isum t
      (fun i => weightAt w (labels (p.block a i).val)) ≤ 0 := by
    intro a
    let inds := List.ofFn (fun i : Fin t => (p.block a i).val)
    have hlen : inds.length = t := by simp [inds]
    have hord : inds.Pairwise (fun i j => i < j) := pairwise_ofFn_increasing _ (p.ordered a)
    have hbounds : ∀ q ∈ inds, p.start ≤ q ∧ q < p.start+k*t := by
      intro q hq
      have he : ∃ i : Fin t, (p.block a i).val = q := by simpa [inds] using hq
      obtain ⟨i,rfl⟩ := he
      exact (p.covers (p.block a i)).mpr ⟨a,i,rfl⟩
    have hcheck : checkProfiles labels (p.start+k*t) (profileTest k t cmp tree)
        inds.length p.start [] = true := by rw [hlen]; exact h.2
    have htest := checkProfiles_sound labels (p.start+k*t) (profileTest k t cmp tree)
      inds p.start [] hord hbounds hcheck
    have hmap : inds.map labels = blockLabels p labels a := by
      unfold inds blockLabels
      exact map_ofFn_eq _ _
    have htest' : profileTest k t cmp tree (blockLabels p labels a) = true := by
      simpa only [List.reverse_nil,List.nil_append,hmap] using htest
    have hle : profileWeight (dualLookup (signature cmp t (blockLabels p labels a)) tree)
        (blockLabels p labels a) ≤ 0 := of_decide_eq_true htest'
    have hsig : signature cmp t (blockLabels p labels a) = sig :=
      common_signature p labels cmp agree common a a0
    rw [hsig] at hle
    rw [← isum_ofFn]
    unfold profileWeight blockLabels at hle
    rw [map_ofFn_eq] at hle
    exact hle
  have hsum := isum_nonpos _ hnonpos
  rw [partition_isum p (fun q => weightAt w (labels q.val))] at hsum
  have hbad : windowTotal n k t p.start labels w ≤ 0 := hsum
  omega

theorem noShuffle_of_windows {n k : Nat} {x : Word n}
    (hk : 0 < k) (labels : Nat → Nat) (cmp : Nat → Nat → Bool)
    (agree : LabelsAgree x labels cmp)
    (checks : ∀ t s, 2 ≤ t → s+k*t ≤ n →
       ∃ tree, windowCheck n k t s labels cmp tree = true) :
    ¬ HasShuffle k x := by
  rintro ⟨t,ht,p,hp⟩
  obtain ⟨tree,hc⟩ := checks t p.start ht p.fits
  exact window_dual_sound hk p labels cmp tree agree hc hp

#print axioms partition_isum
#print axioms checkProfiles_sound
#print axioms common_signature
#print axioms window_dual_sound
#print axioms noShuffle_of_windows

end Nightfall.Shuffle
