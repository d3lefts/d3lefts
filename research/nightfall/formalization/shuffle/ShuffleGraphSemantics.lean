import ShuffleGraphCounts

set_option autoImplicit false
namespace Nightfall.Shuffle.Graph

theorem countLess_filter (xs : List Nat) (x : Nat) :
    countLess xs x=(xs.filter (fun a => decide (a<x))).length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    by_cases h : a<x <;> simp [countLess,List.filter,h,ih] <;> omega

theorem countLess_mono (xs : List Nat) {a b : Nat} (h : a≤b) :
    countLess xs a≤countLess xs b := by
  rw [countLess_filter,countLess_filter]
  apply filter_length_le
  intro i _ hi
  exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hi) h)

theorem countLess_strict (xs : List Nat) {a b : Nat}
    (ha : a∈xs) (hab : a<b) : countLess xs a<countLess xs b := by
  rw [countLess_filter,countLess_filter]
  apply filter_length_lt
  · intro i _ hi
    exact decide_eq_true (Nat.lt_trans (of_decide_eq_true hi) hab)
  · exact ⟨a,ha,by simp,by simp [hab]⟩

theorem countLess_lt_iff (xs : List Nat) {a b : Nat} (ha : a∈xs) :
    countLess xs a<countLess xs b ↔ a<b := by
  constructor
  · intro h
    by_cases hab : a<b
    · exact hab
    · have hh := countLess_mono xs (show b≤a by omega)
      omega
  · exact countLess_strict xs ha

theorem countLess_map_order (xs : List Nat) (f : Nat → Nat) (x : Nat)
    (h : ∀ a∈xs, f a<f x ↔ a<x) :
    countLess (xs.map f) (f x)=countLess xs x := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (by simp)
    have hh := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons,countLess,hh]
    by_cases he : a<x
    · simp [he,ha.mpr he]
    · have hn : ¬ f a<f x := fun h' => he (ha.mp h')
      simp [he,hn]

theorem rankRev_map_order (xs : List Nat) (f : Nat → Nat)
    (h : ∀ a∈xs, ∀ b∈xs, f a<f b ↔ a<b) :
    rankRev (xs.map f)=rankRev xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have htail : ∀ x∈as, ∀ y∈as, f x<f y ↔ x<y :=
      fun x hx y hy => h x (by simp [hx]) y (by simp [hy])
    have hc := countLess_map_order as f a (fun b hb => h b (by simp [hb]) a (by simp))
    simp [rankRev,ih htail,hc]

/-- Canonical ranking is an order-preserving standardization of every
    distinct word, rather than merely an injection on numeric codes. -/
theorem decodeRev_rankRev (xs : List Nat) (h : xs.Nodup) :
    decodeRev xs.length (rankRev xs)=xs.map (countLess xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hn := List.nodup_cons.mp h
    let z := countLess xs x
    let b := xs.length+1
    have hz : z<b := by
      dsimp [z,b]
      have hh := countLess_le xs x
      omega
    have hm : (rankRev xs*b+z)%b=z := by
      rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hz]
    have hd : (rankRev xs*b+z)/b=rankRev xs := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by dsimp [b]; omega),
        Nat.div_eq_of_lt hz,Nat.zero_add]
    change (rankRev xs*b+z)%b ::
      (decodeRev xs.length ((rankRev xs*b+z)/b)).map
        (shiftRank ((rankRev xs*b+z)%b)) = (x::xs).map (countLess (x::xs))
    rw [hm,hd,ih hn.2]
    have hh : countLess (x::xs) x=z := by simp [countLess,z]
    rw [List.map_cons,hh]
    simp only [List.map_map]
    apply congrArg (List.cons z)
    apply List.map_congr_left
    intro y hy
    change shiftRank z (countLess xs y)=countLess (x::xs) y
    have hne : y≠x := fun he => hn.1 (he ▸ hy)
    by_cases hyx : y<x
    · have hc := countLess_strict xs hy hyx
      have hx : ¬ x<y := by omega
      simp [shiftRank,z,hc,countLess,hx]
    · have hxy : x<y := by omega
      have hc := countLess_mono xs (show x≤y by omega)
      have hn' : ¬ countLess xs y<z := by dsimp [z]; omega
      simp [shiftRank,hn',countLess,hxy,Nat.add_comm]

theorem atNat_mem (xs : List Nat) (j : Nat) (hj : j<xs.length) :
    atNat xs j∈xs := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => simp [atNat]
    | succ j =>
      have hh := ih j (by simpa using hj)
      simp [atNat,hh]

theorem atNat_map (xs : List Nat) (f : Nat → Nat) (j : Nat) (hj : j<xs.length) :
    atNat (xs.map f) j=f (atNat xs j) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j (by simpa using hj)

theorem eraseAt_map (xs : List Nat) (f : Nat → Nat) (j : Nat) :
    eraseAt (xs.map f) j=(eraseAt xs j).map f := by
  induction xs generalizing j with
  | nil => rfl
  | cons a as ih =>
    cases j with
    | zero => rfl
    | succ j => simp [eraseAt,ih]

theorem eraseAt_mem (xs : List Nat) (j a : Nat) (h : a∈eraseAt xs j) : a∈xs := by
  induction xs generalizing j with
  | nil => simp [eraseAt] at h
  | cons x xs ih =>
    cases j with
    | zero => exact List.mem_cons.mpr (Or.inr h)
    | succ j =>
      change a∈x::eraseAt xs j at h
      rcases List.mem_cons.mp h with he | he
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons.mpr (Or.inr (ih j he))

theorem eraseAt_nodup (xs : List Nat) (j : Nat) (h : xs.Nodup) :
    (eraseAt xs j).Nodup := by
  induction xs generalizing j with
  | nil => simp [eraseAt]
  | cons a as ih =>
    have hh := List.nodup_cons.mp h
    cases j with
    | zero => exact hh.2
    | succ j =>
      apply List.nodup_cons.mpr
      exact ⟨fun he => hh.1 (eraseAt_mem as j a he),ih j hh.2⟩

theorem map_nodup_of_inj (xs : List Nat) (f : Nat → Nat)
    (hinj : ∀ a b, f a=f b → a=b) (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have hn := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hn.2⟩
    intro hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    exact hn.1 (hinj b a he ▸ hb)

theorem shiftRank_injective (z a b : Nat) (h : shiftRank z a=shiftRank z b) : a=b := by
  by_cases hab : a<b
  · have hh := (shiftRank_lt_iff z a b).mpr hab
    omega
  · by_cases hba : b<a
    · have hh := (shiftRank_lt_iff z b a).mpr hba
      omega
    · omega

theorem decodeRev_nodup (n r : Nat) : (decodeRev n r).Nodup := by
  induction n generalizing r with
  | zero => simp [decodeRev]
  | succ n ih =>
    let z := r%(n+1)
    change (z::(decodeRev n (r/(n+1))).map (shiftRank z)).Nodup
    apply List.nodup_cons.mpr
    refine ⟨?_,map_nodup_of_inj _ _ (shiftRank_injective z) (ih _)⟩
    intro h
    obtain ⟨a,_,he⟩ := List.mem_map.mp h
    exact shiftRank_ne_new z a he

theorem deletion_standardize (xs : List Nat) (j : Nat)
    (h : xs.Nodup) (hj : j<xs.length) :
    atNat (deletionCodes (decodeRev xs.length (rankRev xs))) j =
      rankRev (eraseAt xs j) := by
  rw [deletionCodes_correct _ _ (by rwa [decodeRev_length]),
    decodeRev_rankRev xs h,eraseAt_map]
  apply rankRev_map_order
  intro a ha b _
  exact countLess_lt_iff xs (eraseAt_mem xs j a ha)

def cutStep (prev : Nat → Match) (c : Cuts) (a : Nat×Nat) : Cuts :=
  let b := prev a.2
  (if b.2 then max c.1 (a.1+1) else c.1,
   if b.1 then min c.2 (a.1+1) else c.2)

theorem cutStep_inc (prev : Nat → Match) (c : Cuts) (a : Nat×Nat) (z : Nat) :
    decide ((cutStep prev c a).2≤z) =
      (decide (c.2≤z) || ((prev a.2).1 && decide (a.1<z))) := by
  cases h : (prev a.2).1 with
  | false => simp [cutStep,h]
  | true =>
    by_cases hc : c.2≤a.1+1
    · by_cases h₁ : c.2≤z <;> by_cases h₂ : a.1<z <;>
        simp [cutStep,h,Nat.min_eq_left hc,h₁,h₂] <;> omega
    · have hc' : a.1+1≤c.2 := by omega
      by_cases h₁ : c.2≤z <;> by_cases h₂ : a.1<z <;>
        simp [cutStep,h,Nat.min_eq_right hc',h₁,h₂] <;> omega

theorem cutStep_dec (prev : Nat → Match) (c : Cuts) (a : Nat×Nat) (z : Nat) :
    decide (z<(cutStep prev c a).1) =
      (decide (z<c.1) || ((prev a.2).2 && decide (z≤a.1))) := by
  cases h : (prev a.2).2 with
  | false => simp [cutStep,h]
  | true =>
    by_cases hc : c.1≤a.1+1
    · by_cases h₁ : z<c.1 <;> by_cases h₂ : z≤a.1 <;>
        simp [cutStep,h,Nat.max_eq_right hc,h₁,h₂] <;> omega
    · have hc' : a.1+1≤c.1 := by omega
      by_cases h₁ : z<c.1 <;> by_cases h₂ : z≤a.1 <;>
        simp [cutStep,h,Nat.max_eq_left hc',h₁,h₂] <;> omega

theorem fold_inc (prev : Nat → Match) (ps : List (Nat×Nat)) (c : Cuts) (z : Nat) :
    decide ((ps.foldl (cutStep prev) c).2≤z) =
      (decide (c.2≤z) || ps.any (fun a => (prev a.2).1 && decide (a.1<z))) := by
  induction ps generalizing c with
  | nil =>
    change decide (c.2≤z)=(decide (c.2≤z) || false)
    simp
  | cons a as ih =>
    change decide ((as.foldl (cutStep prev) (cutStep prev c a)).2≤z) =
      (decide (c.2≤z) || (((prev a.2).1 && decide (a.1<z)) ||
        as.any (fun a => (prev a.2).1 && decide (a.1<z))))
    rw [ih (cutStep prev c a),cutStep_inc,Bool.or_assoc]

theorem fold_dec (prev : Nat → Match) (ps : List (Nat×Nat)) (c : Cuts) (z : Nat) :
    decide (z<(ps.foldl (cutStep prev) c).1) =
      (decide (z<c.1) || ps.any (fun a => (prev a.2).2 && decide (z≤a.1))) := by
  induction ps generalizing c with
  | nil =>
    change decide (z<c.1)=(decide (z<c.1) || false)
    simp
  | cons a as ih =>
    change decide (z<(as.foldl (cutStep prev) (cutStep prev c a)).1) =
      (decide (z<c.1) || (((prev a.2).2 && decide (z≤a.1)) ||
        as.any (fun a => (prev a.2).2 && decide (z≤a.1))))
    rw [ih (cutStep prev c a),cutStep_dec,Bool.or_assoc]

theorem zip_mem_at (p ds : List Nat) (a b : Nat) (h : p.length=ds.length) :
    (a,b)∈p.zip ds ↔ ∃ j, j<p.length ∧ atNat p j=a ∧ atNat ds j=b := by
  induction p generalizing ds with
  | nil => simp
  | cons x xs ih =>
    cases ds with
    | nil => simp at h
    | cons y ys =>
      have hl : xs.length=ys.length := by simpa using h
      simp only [List.zip_cons_cons,List.mem_cons]
      constructor
      · rintro (he | hm)
        · cases he
          exact ⟨0,by simp,rfl,rfl⟩
        · obtain ⟨j,hj,h₁,h₂⟩ := (ih ys hl).mp hm
          exact ⟨j+1,by simp; omega,h₁,h₂⟩
      · rintro ⟨j,hj,h₁,h₂⟩
        cases j with
        | zero =>
          change x=a at h₁
          change y=b at h₂
          subst a; subst b
          exact Or.inl rfl
        | succ j =>
          exact Or.inr ((ih ys hl).mpr ⟨j,by simpa using hj,h₁,h₂⟩)

theorem cuts_inc_exists (w : Nat) (prev : Nat → Match) (p ds : List Nat)
    (z : Nat) (hz : z<w) (h : p.length=ds.length) :
    (cutsFor w prev p ds).2≤z ↔
      ∃ j, j<p.length ∧ (prev (atNat ds j)).1=true ∧ atNat p j<z := by
  have hb := fold_inc prev (p.zip ds) (0,w) z
  change decide ((cutsFor w prev p ds).2≤z) =
    (decide (w≤z) || (p.zip ds).any (fun a => (prev a.2).1 && decide (a.1<z))) at hb
  have hn : ¬ w≤z := by omega
  simp only [hn,decide_false,Bool.false_or] at hb
  constructor
  · intro hi
    have hh : (p.zip ds).any (fun a => (prev a.2).1 && decide (a.1<z))=true := by
      rw [←hb]
      exact decide_eq_true hi
    obtain ⟨⟨a,b⟩,hm,ha⟩ := List.any_eq_true.mp hh
    simp only [Bool.and_eq_true] at ha
    obtain ⟨j,hj,h₁,h₂⟩ := (zip_mem_at p ds a b h).mp hm
    exact ⟨j,hj,by rw [h₂]; exact ha.1,by rw [h₁]; exact of_decide_eq_true ha.2⟩
  · rintro ⟨j,hj,h₁,h₂⟩
    have hm := (zip_mem_at p ds (atNat p j) (atNat ds j) h).mpr ⟨j,hj,rfl,rfl⟩
    have hh : (p.zip ds).any (fun a => (prev a.2).1 && decide (a.1<z))=true :=
      List.any_eq_true.mpr ⟨_,hm,by simp [h₁,h₂]⟩
    rw [←hb] at hh
    exact of_decide_eq_true hh

theorem cuts_dec_exists (w : Nat) (prev : Nat → Match) (p ds : List Nat)
    (z : Nat) (h : p.length=ds.length) :
    z<(cutsFor w prev p ds).1 ↔
      ∃ j, j<p.length ∧ (prev (atNat ds j)).2=true ∧ z≤atNat p j := by
  have hb := fold_dec prev (p.zip ds) (0,w) z
  change decide (z<(cutsFor w prev p ds).1) =
    (decide (z<0) || (p.zip ds).any (fun a => (prev a.2).2 && decide (z≤a.1))) at hb
  simp at hb
  constructor
  · intro hi
    have hh : (p.zip ds).any (fun a => (prev a.2).2 && decide (z≤a.1))=true := by
      rw [←hb]
      exact decide_eq_true hi
    obtain ⟨⟨a,b⟩,hm,ha⟩ := List.any_eq_true.mp hh
    simp only [Bool.and_eq_true] at ha
    obtain ⟨j,hj,h₁,h₂⟩ := (zip_mem_at p ds a b h).mp hm
    exact ⟨j,hj,by rw [h₂]; exact ha.1,by rw [h₁]; exact of_decide_eq_true ha.2⟩
  · rintro ⟨j,hj,h₁,h₂⟩
    have hm := (zip_mem_at p ds (atNat p j) (atNat ds j) h).mpr ⟨j,hj,rfl,rfl⟩
    have hh : (p.zip ds).any (fun a => (prev a.2).2 && decide (z≤a.1))=true :=
      List.any_eq_true.mpr ⟨_,hm,by simp [h₁,h₂]⟩
    rw [←hb] at hh
    exact of_decide_eq_true hh

/-- Exact recursive perfect matching of a reversed word: the last
    original position chooses its partner, then both are removed. -/
def PerfectMatching : Nat → Bool → List Nat → Prop
  | 0,_,p => p=[]
  | k+1,b,p => match p with
    | [] => False
    | x::xs => ∃ j, j<xs.length ∧
        (decide (atNat xs j<x):Bool)=b ∧ PerfectMatching k b (eraseAt xs j)

theorem exactMatch_correct (k : Nat) (p : List Nat) (hl : p.length=2*k)
    (hn : p.Nodup) :
    ((exactMatch k (rankRev p)).1=true ↔ PerfectMatching k true p) ∧
    ((exactMatch k (rankRev p)).2=true ↔ PerfectMatching k false p) := by
  induction k generalizing p with
  | zero =>
    cases p with
    | nil => simp [exactMatch,matchFromCuts,PerfectMatching]
    | cons x xs => simp at hl
  | succ k ih =>
    cases p with
    | nil => simp at hl
    | cons x xs =>
      have htail := (List.nodup_cons.mp hn).2
      let w := 2*(k+1)
      let z := countLess xs x
      have hw : xs.length+1=w := by simpa [w] using hl
      have hz : z<w := by
        dsimp [z]
        have h := countLess_le xs x
        omega
      have hcode : rankRev (x::xs)=rankRev xs*w+z := by simp [rankRev,hw,z]
      have hm : rankRev (x::xs)%w=z := by rw [hcode,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hz]
      have hd : rankRev (x::xs)/w=rankRev xs := by
        rw [hcode,Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hz,Nat.zero_add]
      let p' := decodeRev xs.length (rankRev xs)
      let ds := deletionCodes p'
      let c := cutsFor w (exactMatch k) p' ds
      have hlen : p'.length=xs.length := decodeRev_length _ _
      have hds : p'.length=ds.length := (deletionCodes_length p').symm
      have hc : exactMatch (k+1) (rankRev (x::xs)) =
          (decide (c.2≤z),decide (z<c.1)) := by
        unfold exactMatch matchFromCuts
        simp only [Nat.succ_ne_zero,if_false]
        change ((decide ((exactCuts (k+1) (rankRev (x::xs)/w)).2≤rankRev (x::xs)%w)),
          decide (rankRev (x::xs)%w<(exactCuts (k+1) (rankRev (x::xs)/w)).1)) = _
        rw [hm,hd]
        have he : exactCuts (k+1) (rankRev xs)=c := by
          change cutsFor w (exactMatch k) (decodeRev (w-1) (rankRev xs))
            (deletionCodes (decodeRev (w-1) (rankRev xs)))=c
          rw [show w-1=xs.length by omega]
        rw [he]
      have hcodeAt : ∀ j, j<xs.length → atNat ds j=rankRev (eraseAt xs j) :=
        fun j hj => deletion_standardize xs j htail hj
      have hcmp : ∀ j, j<xs.length → (atNat p' j<z ↔ atNat xs j<x) := by
        intro j hj
        change atNat (decodeRev xs.length (rankRev xs)) j<z ↔ _
        rw [decodeRev_rankRev xs htail,atNat_map _ _ _ hj]
        exact countLess_lt_iff xs (atNat_mem xs j hj)
      have hrest : ∀ j, j<xs.length →
          ((exactMatch k (rankRev (eraseAt xs j))).1=true ↔ PerfectMatching k true (eraseAt xs j)) ∧
          ((exactMatch k (rankRev (eraseAt xs j))).2=true ↔ PerfectMatching k false (eraseAt xs j)) := by
        intro j hj
        have he := eraseAt_length xs j hj
        exact ih _ (by dsimp [w] at hw; omega) (eraseAt_nodup xs j htail)
      rw [hc]
      simp only [Prod.fst,Prod.snd,decide_eq_true_eq,PerfectMatching]
      constructor
      · rw [show c.2≤z ↔ ∃ j, j<p'.length ∧ (exactMatch k (atNat ds j)).1=true ∧ atNat p' j<z from
            cuts_inc_exists w (exactMatch k) p' ds z hz hds]
        constructor
        · rintro ⟨j,hj,h₁,h₂⟩
          have hj' : j<xs.length := by rwa [hlen] at hj
          rw [hcodeAt j hj'] at h₁
          exact ⟨j,hj',(hcmp j hj').mp h₂,(hrest j hj').1.mp h₁⟩
        · rintro ⟨j,hj,h₁,h₂⟩
          refine ⟨j,by rwa [hlen],?_,(hcmp j hj).mpr h₁⟩
          rw [hcodeAt j hj]
          exact (hrest j hj).1.mpr h₂
      · rw [show z<c.1 ↔ ∃ j, j<p'.length ∧ (exactMatch k (atNat ds j)).2=true ∧ z≤atNat p' j from
            cuts_dec_exists w (exactMatch k) p' ds z hds]
        constructor
        · rintro ⟨j,hj,h₁,h₂⟩
          have hj' : j<xs.length := by rwa [hlen] at hj
          rw [hcodeAt j hj'] at h₁
          have hn' : ¬ atNat xs j<x := by
            intro he
            have hh := (hcmp j hj').mpr he
            omega
          exact ⟨j,hj',decide_eq_false hn',(hrest j hj').2.mp h₁⟩
        · rintro ⟨j,hj,h₁,h₂⟩
          have hn' : ¬ atNat xs j<x := of_decide_eq_false h₁
          refine ⟨j,by rwa [hlen],?_,?_⟩
          · rw [hcodeAt j hj]
            exact (hrest j hj).2.mpr h₂
          · by_cases he : atNat p' j<z
            · exact False.elim (hn' ((hcmp j hj).mp he))
            · omega

#print axioms decodeRev_rankRev
#print axioms decodeRev_nodup
#print axioms deletion_standardize
#print axioms cuts_inc_exists
#print axioms cuts_dec_exists
#print axioms exactMatch_correct
end Nightfall.Shuffle.Graph
