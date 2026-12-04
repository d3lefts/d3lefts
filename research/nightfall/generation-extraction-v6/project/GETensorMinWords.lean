import GETensorAxisCode

/-! §9.1: all-depth [3,2,2] tensor code geometry, in the existing
axis-parity representation. The recursive Hamming weight counts each
site once. Minimum words have one zero slice and two identical
minimum slices, precisely the nonzero pure words. -/
namespace Nightfall.GEv6.TensorAxis

def axisWeight : (L : ℕ) → (Sites L → ZMod 2) → ℕ
  | 0, w => if w PUnit.unit = 0 then 0 else 1
  | L+1, w => axisWeight L (fun x => w (0,x)) +
      axisWeight L (fun x => w (1,x)) + axisWeight L (fun x => w (2,x))

theorem axisWeight_zero (L : ℕ) : axisWeight L 0 = 0 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    change axisWeight L 0 + axisWeight L 0 + axisWeight L 0 = 0
    rw [ih]

@[simp] theorem axisWeight_zero_fun (L : ℕ) :
    axisWeight L (fun _ : Sites L => (0 : ZMod 2)) = 0 := by
  change axisWeight L 0 = 0
  exact axisWeight_zero L

theorem axisWeight_pos (L : ℕ) (w : Sites L → ZMod 2) (h : w ≠ 0) :
    0 < axisWeight L w := by
  induction L with
  | zero =>
    have he : w PUnit.unit ≠ 0 := by
      intro hz
      apply h
      funext x
      cases x
      exact hz
    simp [axisWeight,he]
  | succ L ih =>
    have hex : ∃ i : Fin 3, (fun x : Sites L => w (i,x)) ≠ 0 := by
      by_contra! hh
      apply h
      funext z
      obtain ⟨i,x⟩ := z
      exact congrFun (hh i) x
    obtain ⟨i,hi⟩ := hex
    have hp := ih _ hi
    change 0 < axisWeight L (fun x => w (0,x)) +
      axisWeight L (fun x => w (1,x)) + axisWeight L (fun x => w (2,x))
    fin_cases i
    · change 0 < axisWeight L (fun x => w (0,x)) at hp
      omega
    · change 0 < axisWeight L (fun x => w (1,x)) at hp
      omega
    · change 0 < axisWeight L (fun x => w (2,x)) at hp
      omega

theorem binary_triple_nonzero :
    ∀ a b c : ZMod 2, a+b+c=0 → (a≠0 ∨ b≠0 ∨ c≠0) →
      (a≠0 ∧ b≠0) ∨ (a≠0 ∧ c≠0) ∨ (b≠0 ∧ c≠0) := by
  intro a b c h hn
  by_cases ha : a=0
  · by_cases hb : b=0
    · have hc : c=0 := by simpa [ha,hb] using h
      exact (hn.elim (fun h => h ha) (fun h => h.elim (fun h => h hb) (fun h => h hc))).elim
    · right; right
      refine ⟨hb,?_⟩
      intro hc
      exact hb (by simpa [ha,hc] using h)
  · by_cases hb : b=0
    · right; left
      refine ⟨ha,?_⟩
      intro hc
      exact ha (by simpa [hb,hc] using h)
    · exact Or.inl ⟨ha,hb⟩

theorem two_slices_nonzero (L : ℕ) (w : Sites (L+1) → ZMod 2)
    (hw : AxisParity (L+1) w) (hn : w ≠ 0) :
    ((fun x : Sites L => w (0,x)) ≠ 0 ∧ (fun x : Sites L => w (1,x)) ≠ 0) ∨
    ((fun x : Sites L => w (0,x)) ≠ 0 ∧ (fun x : Sites L => w (2,x)) ≠ 0) ∨
    ((fun x : Sites L => w (1,x)) ≠ 0 ∧ (fun x : Sites L => w (2,x)) ≠ 0) := by
  have hex : ∃ z : Sites (L+1), w z ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨⟨i,x⟩,hx⟩ := hex
  have hpoint : w (0,x) ≠ 0 ∨ w (1,x) ≠ 0 ∨ w (2,x) ≠ 0 := by
    fin_cases i
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have hh := binary_triple_nonzero _ _ _ (hw.1 x) hpoint
  have hslice (j : Fin 3) (hj : w (j,x) ≠ 0) :
      (fun y : Sites L => w (j,y)) ≠ 0 := by
    intro hz
    exact hj (congrFun hz x)
  rcases hh with h | h | h
  · exact Or.inl ⟨hslice 0 h.1,hslice 1 h.2⟩
  · exact Or.inr (Or.inl ⟨hslice 0 h.1,hslice 2 h.2⟩)
  · exact Or.inr (Or.inr ⟨hslice 1 h.1,hslice 2 h.2⟩)

/-- The all-depth distance lower bound, including depth zero. -/
theorem axis_distance_lower (L : ℕ) (w : Sites L → ZMod 2)
    (hw : AxisParity L w) (hn : w ≠ 0) : 2^L ≤ axisWeight L w := by
  induction L with
  | zero =>
    have hp := axisWeight_pos 0 w hn
    norm_num
    omega
  | succ L ih =>
    have h := two_slices_nonzero L w hw hn
    change 2^(L+1) ≤ axisWeight L (fun x => w (0,x)) +
      axisWeight L (fun x => w (1,x)) + axisWeight L (fun x => w (2,x))
    rw [pow_succ]
    rcases h with h | h | h
    · have h0 := ih _ (hw.2 0) h.1
      have h1 := ih _ (hw.2 1) h.2
      omega
    · have h0 := ih _ (hw.2 0) h.1
      have h2 := ih _ (hw.2 2) h.2
      omega
    · have h1 := ih _ (hw.2 1) h.1
      have h2 := ih _ (hw.2 2) h.2
      omega

/-- Any two nonzero tensor codewords intersect in support. -/
theorem axis_intersecting (L : ℕ) (w v : Sites L → ZMod 2)
    (hw : AxisParity L w) (hv : AxisParity L v) (hwn : w ≠ 0) (hvn : v ≠ 0) :
    ∃ x : Sites L, w x ≠ 0 ∧ v x ≠ 0 := by
  induction L with
  | zero =>
    refine ⟨PUnit.unit,?_,?_⟩
    · intro h
      apply hwn
      funext x
      cases x
      exact h
    · intro h
      apply hvn
      funext x
      cases x
      exact h
  | succ L ih =>
    have ha := two_slices_nonzero L w hw hwn
    have hb := two_slices_nonzero L v hv hvn
    have hcommon : ∃ i : Fin 3,
        (fun x : Sites L => w (i,x)) ≠ 0 ∧ (fun x : Sites L => v (i,x)) ≠ 0 := by
      rcases ha with a | a | a <;> rcases hb with b | b | b
      · exact ⟨0,a.1,b.1⟩
      · exact ⟨0,a.1,b.1⟩
      · exact ⟨1,a.2,b.1⟩
      · exact ⟨0,a.1,b.1⟩
      · exact ⟨0,a.1,b.1⟩
      · exact ⟨2,a.2,b.2⟩
      · exact ⟨1,a.1,b.2⟩
      · exact ⟨2,a.2,b.2⟩
      · exact ⟨1,a.1,b.1⟩
    obtain ⟨i,hi,hj⟩ := hcommon
    obtain ⟨x,hx,hy⟩ := ih _ _ (hw.2 i) (hv.2 i) hi hj
    exact ⟨(i,x),hx,hy⟩

/-- A pure word is specified by the missing (zero) symbol on every
ternary axis. This indexes the 3^L nonzero rank-one words. -/
def pureWord : (L : ℕ) → Sites L → Sites L → ZMod 2
  | 0, _, _ => 1
  | L+1, (j,r), (i,x) => if i=j then 0 else pureWord L r x

theorem axisParity_zero (L : ℕ) : AxisParity L (0 : Sites L → ZMod 2) := by
  induction L with
  | zero => trivial
  | succ L ih =>
    refine ⟨fun _ => ?_,fun _ => ?_⟩
    · change (0:ZMod 2)+0+0=0
      norm_num
    · change AxisParity L 0
      exact ih

theorem pureWord_parity (L : ℕ) (r : Sites L) : AxisParity L (pureWord L r) := by
  induction L with
  | zero => trivial
  | succ L ih =>
    obtain ⟨j,r⟩ := r
    change (_ ∧ _)
    constructor
    · intro x
      change (if (0:Fin 3)=j then 0 else pureWord L r x) +
        (if (1:Fin 3)=j then 0 else pureWord L r x) +
        (if (2:Fin 3)=j then 0 else pureWord L r x) = 0
      have hh : ∀ z : ZMod 2, z+z=0 := by decide
      fin_cases j <;> simp [hh]
    · intro i
      by_cases h : i=j
      · have he : (fun x : Sites L => pureWord (L+1) (j,r) (i,x)) = 0 := by
          funext x
          change (if i=j then 0 else pureWord L r x)=0
          rw [if_pos h]
        rw [he]
        exact axisParity_zero L
      · have he : (fun x : Sites L => pureWord (L+1) (j,r) (i,x)) = pureWord L r := by
          funext x
          change (if i=j then 0 else pureWord L r x)=pureWord L r x
          rw [if_neg h]
        rw [he]
        exact ih r

theorem pureWord_weight (L : ℕ) (r : Sites L) : axisWeight L (pureWord L r) = 2^L := by
  induction L with
  | zero => norm_num [axisWeight,pureWord]
  | succ L ih =>
    obtain ⟨j,r⟩ := r
    change axisWeight L (fun x => if (0:Fin 3)=j then 0 else pureWord L r x) +
      axisWeight L (fun x => if (1:Fin 3)=j then 0 else pureWord L r x) +
      axisWeight L (fun x => if (2:Fin 3)=j then 0 else pureWord L r x) = 2^(L+1)
    rw [pow_succ]
    fin_cases j <;> simp [axisWeight_zero_fun,ih] <;> omega

theorem pureWord_nonzero (L : ℕ) (r : Sites L) : pureWord L r ≠ 0 := by
  intro h
  have hw := pureWord_weight L r
  rw [h,axisWeight_zero] at hw
  exact (pow_ne_zero L (by decide : (2:ℕ) ≠ 0)) hw.symm

theorem binary_triple_zero_right : ∀ a b c : ZMod 2,
    a+b+c=0 → c=0 → a=b := by decide
theorem binary_triple_zero_middle : ∀ a b c : ZMod 2,
    a+b+c=0 → b=0 → a=c := by decide
theorem binary_triple_zero_left : ∀ a b c : ZMod 2,
    a+b+c=0 → a=0 → b=c := by decide

/-- Equality in the distance bound forces a pure word, with no
all-depth classification hypothesis supplied. -/
theorem minimum_word_pure (L : ℕ) (w : Sites L → ZMod 2)
    (hw : AxisParity L w) (hn : w ≠ 0) (hmin : axisWeight L w = 2^L) :
    ∃ r : Sites L, w = pureWord L r := by
  induction L with
  | zero =>
    refine ⟨PUnit.unit,?_⟩
    funext x
    cases x
    have h : w PUnit.unit ≠ 0 := by
      intro hz
      apply hn
      funext y
      cases y
      exact hz
    have hh : ∀ z : ZMod 2, z ≠ 0 → z=1 := by decide
    exact hh _ h
  | succ L ih =>
    let a : Sites L → ZMod 2 := fun x => w (0,x)
    let b : Sites L → ZMod 2 := fun x => w (1,x)
    let c : Sites L → ZMod 2 := fun x => w (2,x)
    have ha : AxisParity L a := hw.2 0
    have hb : AxisParity L b := hw.2 1
    have hc : AxisParity L c := hw.2 2
    have hsum : axisWeight L a + axisWeight L b + axisWeight L c = 2^L*2 := by
      rw [← pow_succ]
      exact hmin
    have hpar (x : Sites L) : a x+b x+c x=0 := hw.1 x
    have hpow : 0 < 2^L := pow_pos (by decide : (0:ℕ)<2) _
    have hh := two_slices_nonzero L w hw hn
    change (a≠0 ∧ b≠0) ∨ (a≠0 ∧ c≠0) ∨ (b≠0 ∧ c≠0) at hh
    rcases hh with h | h | h
    · have hwa := axis_distance_lower L a ha h.1
      have hwb := axis_distance_lower L b hb h.2
      have hcz : c=0 := by
        by_contra hc'
        have hwc := axis_distance_lower L c hc hc'
        omega
      have he : a=b := funext fun x => binary_triple_zero_right _ _ _ (hpar x) (congrFun hcz x)
      have hm : axisWeight L a = 2^L := by
        rw [hcz,axisWeight_zero] at hsum
        omega
      obtain ⟨r,hr⟩ := ih a ha h.1 hm
      refine ⟨(2,r),?_⟩
      funext z
      obtain ⟨i,x⟩ := z
      fin_cases i
      · simpa [pureWord,a] using congrFun hr x
      · have hb' : b=pureWord L r := he.symm.trans hr
        simpa [pureWord,b] using congrFun hb' x
      · simpa [pureWord,c] using congrFun hcz x
    · have hwa := axis_distance_lower L a ha h.1
      have hwc := axis_distance_lower L c hc h.2
      have hbz : b=0 := by
        by_contra hb'
        have hwb := axis_distance_lower L b hb hb'
        omega
      have he : a=c := funext fun x => binary_triple_zero_middle _ _ _ (hpar x) (congrFun hbz x)
      have hm : axisWeight L a = 2^L := by
        rw [hbz,axisWeight_zero] at hsum
        omega
      obtain ⟨r,hr⟩ := ih a ha h.1 hm
      refine ⟨(1,r),?_⟩
      funext z
      obtain ⟨i,x⟩ := z
      fin_cases i
      · simpa [pureWord,a] using congrFun hr x
      · simpa [pureWord,b] using congrFun hbz x
      · have hc' : c=pureWord L r := he.symm.trans hr
        simpa [pureWord,c] using congrFun hc' x
    · have hwb := axis_distance_lower L b hb h.1
      have hwc := axis_distance_lower L c hc h.2
      have haz : a=0 := by
        by_contra ha'
        have hwa := axis_distance_lower L a ha ha'
        omega
      have he : b=c := funext fun x => binary_triple_zero_left _ _ _ (hpar x) (congrFun haz x)
      have hm : axisWeight L b = 2^L := by
        rw [haz,axisWeight_zero] at hsum
        omega
      obtain ⟨r,hr⟩ := ih b hb h.1 hm
      refine ⟨(0,r),?_⟩
      funext z
      obtain ⟨i,x⟩ := z
      fin_cases i
      · simpa [pureWord,a] using congrFun haz x
      · simpa [pureWord,b] using congrFun hr x
      · have hc' : c=pureWord L r := he.symm.trans hr
        simpa [pureWord,c] using congrFun hc' x

theorem minimum_word_iff_pure (L : ℕ) (w : Sites L → ZMod 2) :
    (AxisParity L w ∧ w ≠ 0 ∧ axisWeight L w = 2^L) ↔
      ∃ r : Sites L, w = pureWord L r := by
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact minimum_word_pure L w h1 h2 h3
  · rintro ⟨r,rfl⟩
    exact ⟨pureWord_parity L r,pureWord_nonzero L r,pureWord_weight L r⟩

end Nightfall.GEv6.TensorAxis
