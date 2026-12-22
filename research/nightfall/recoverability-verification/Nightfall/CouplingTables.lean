import Nightfall.Phase
import Nightfall.ProductProfiles
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace Nightfall.Recoverability

abbrev SignTable := Bool → Bool → ℂ

noncomputable def rowMean (Z : SignTable) (p : Bool) : ℂ := (Z p false + Z p true)/2

noncomputable def colMean (Z : SignTable) (q : Bool) : ℂ := (Z false q + Z true q)/2

noncomputable def tableMean (Z : SignTable) : ℂ := (rowMean Z false + rowMean Z true)/2

noncomputable def colVisibility (Z : SignTable) : ℝ :=
  (‖colMean Z false‖ + ‖colMean Z true‖)/2

/-- Algebraic version of the asymmetric two-sign phase table.
    It needs no angle choices or trigonometric identities. -/
noncomputable def asymmetricTable (r a : ℝ) : SignTable :=
  fun p q =>
    (⟨r, if p then -Real.sqrt (1-r^2) else Real.sqrt (1-r^2)⟩ : ℂ) *
    (⟨a, if p = q then Real.sqrt (1-a^2) else -Real.sqrt (1-a^2)⟩ : ℂ)

theorem abs_pair_mean (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (|A+B|+|A-B|)/2 = max A B := by
  rw [abs_of_nonneg (add_nonneg ha hb)]
  by_cases h : A ≤ B
  · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h)),max_eq_left (le_of_not_ge h)]; ring

theorem asymmetric_table_properties (r a : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (∀ p q, Complex.normSq (asymmetricTable r a p q) = 1) ∧
    (‖tableMean (asymmetricTable r a)‖ = r*a) ∧
    (∀ p, ‖rowMean (asymmetricTable r a) p‖ = a) ∧
    colVisibility (asymmetricTable r a) =
      max (r*a) (Real.sqrt (1-r^2) * Real.sqrt (1-a^2)) := by
  let s := Real.sqrt (1-r^2)
  let b := Real.sqrt (1-a^2)
  have hs : s^2 = 1-r^2 := Real.sq_sqrt (by nlinarith)
  have hb : b^2 = 1-a^2 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hrow (p : Bool) : rowMean (asymmetricTable r a) p =
      (⟨a*r,if p then -(a*s) else a*s⟩ : ℂ) := by
    cases p <;> apply Complex.ext <;>
      simp [rowMean,asymmetricTable,s,Complex.mul_re,Complex.mul_im] <;> ring
  have hcol0 : colMean (asymmetricTable r a) false = ((r*a-s*b : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [colMean,asymmetricTable,s,b,Complex.mul_re,Complex.mul_im]; ring
  have hcol1 : colMean (asymmetricTable r a) true = ((r*a+s*b : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [colMean,asymmetricTable,s,b,Complex.mul_re,Complex.mul_im]; ring
  refine ⟨?_,?_,?_,?_⟩
  · intro p q
    unfold asymmetricTable
    rw [Complex.normSq_mul,Complex.normSq_apply,Complex.normSq_apply]
    have hs' : r*r+s*s=1 := by nlinarith
    have hb' : a*a+b*b=1 := by nlinarith
    change (r*r+(if p then -s else s)*(if p then -s else s))*
      (a*a+(if p=q then b else -b)*(if p=q then b else -b))=1
    cases p <;> cases q <;> simp [hs',hb']
  · have hmean : tableMean (asymmetricTable r a) = ((r*a : ℝ) : ℂ) := by
      unfold tableMean
      rw [hrow,hrow]
      apply Complex.ext <;> simp; ring
    rw [hmean,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr ha)]
  · intro p
    rw [hrow]
    have hsq : ‖(⟨a*r,if p then -(a*s) else a*s⟩ : ℂ)‖^2 = a^2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      cases p <;> simp <;> calc
        _ = a^2*(r^2+s^2) := by ring
        _ = a^2 := by rw [hs]; ring
    have h := norm_nonneg (⟨a*r,if p then -(a*s) else a*s⟩ : ℂ)
    nlinarith
  · unfold colVisibility
    rw [hcol0,hcol1,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,add_comm]
    exact abs_pair_mean (r*a) (s*b) (mul_nonneg hr ha) (mul_nonneg hs0 hb0)

/-- The exact asymmetric-table existence lemma, including all zero
    boundary cases, with no appeal to a numerical optimization. -/
theorem asymmetric_table_existence (y x : ℝ)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) :
    ∃ (Z : SignTable) (a : ℝ), 0 ≤ a ∧ a ≤ x ∧
      (∀ p q, Complex.normSq (Z p q) = 1) ∧
      ‖tableMean Z‖ = y ∧ (∀ p, ‖rowMean Z p‖ = a) ∧
      max a (colVisibility Z) = x := by
  have hx0 := hy.trans hyx
  by_cases hyz : y=0
  · let r := Real.sqrt (1-x^2)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r^2 = 1-x^2 := Real.sq_sqrt (by nlinarith)
    have hr1 : r ≤ 1 := by nlinarith
    have hs : Real.sqrt (1-r^2) = x := by
      rw [hr2,show 1-(1-x^2)=x^2 by ring,Real.sqrt_sq_eq_abs,abs_of_nonneg hx0]
    obtain ⟨hunit,hm,hrow,hcol⟩ := asymmetric_table_properties r 0 hr hr1 le_rfl (by norm_num)
    refine ⟨asymmetricTable r 0,0,le_rfl,hx0,hunit,?_,hrow,?_⟩
    · simpa [hyz] using hm
    · rw [hcol,hs]
      simp [max_eq_right hx0]
  · have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hyz)
    have hxp := hyp.trans_le hyx
    let d := fun a : ℝ => Real.sqrt (1-(y/a)^2)*Real.sqrt (1-a^2)
    have hchoose : ∃ a ∈ Set.Icc y x, max a (max y (d a)) = x := by
      by_cases hdx : d x ≤ x
      · exact ⟨x,⟨hyx,le_rfl⟩,max_eq_left (max_le hyx hdx)⟩
      · have hcont : ContinuousOn d (Set.Icc y x) := by
          apply ContinuousOn.mul
          · have hdiv : ContinuousOn (fun a : ℝ => y/a) (Set.Icc y x) :=
              continuousOn_const.div continuousOn_id (fun a ha => (hyp.trans_le ha.1).ne')
            exact (continuousOn_const.sub (hdiv.pow 2)).sqrt
          · exact (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt
        have hdy : d y=0 := by simp [d,hyz]
        obtain ⟨a,haI,hea⟩ := intermediate_value_Icc hyx hcont
          (show x ∈ Set.Icc (d y) (d x) from ⟨by simpa [hdy] using hx0,le_of_not_ge hdx⟩)
        exact ⟨a,haI,by rw [hea,max_eq_right hyx,max_eq_right haI.2]⟩
    obtain ⟨a,haI,haeq⟩ := hchoose
    have ha0 := hy.trans haI.1
    have hap := hyp.trans_le haI.1
    let r := y/a
    have hr : 0 ≤ r := div_nonneg hy ha0
    have hr1 : r ≤ 1 := (div_le_one hap).mpr haI.1
    have hra : r*a = y := div_mul_cancel₀ _ hap.ne'
    obtain ⟨hunit,hm,hrow,hcol⟩ := asymmetric_table_properties r a hr hr1 ha0 (haI.2.trans hx)
    refine ⟨asymmetricTable r a,a,ha0,haI.2,hunit,hm.trans hra,hrow,?_⟩
    rw [hcol,hra]
    exact haeq

noncomputable def signedUnit (c : ℝ) (p : Bool) : ℂ :=
  ⟨c,if p then -Real.sqrt (1-c^2) else Real.sqrt (1-c^2)⟩

theorem signedUnit_normSq (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (p : Bool) :
    Complex.normSq (signedUnit c p) = 1 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-c^2 by nlinarith)
  cases p <;> simp [signedUnit,Complex.normSq_apply] <;> nlinarith

theorem signedUnit_norm (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (p : Bool) :
    ‖signedUnit c p‖ = 1 := by
  have hs := signedUnit_normSq c hc hc1 p
  rw [Complex.normSq_eq_norm_sq] at hs
  nlinarith [norm_nonneg (signedUnit c p)]

noncomputable def mixedSignTable (c d t : ℝ) : SignTable :=
  fun p q => signedUnit c p * signedUnit d q * signedUnit t (Bool.xor p q)

noncomputable def rowVisibility (Z : SignTable) : ℝ :=
  (‖rowMean Z false‖ + ‖rowMean Z true‖)/2

/-- Algebraic three-angle identities. The symbols c,d,t are their
    cosines, so the construction is expressed directly using radicals. -/
theorem mixed_sign_table_properties (c d t : ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let A := Real.sqrt (1-c^2)
    let B := Real.sqrt (1-d^2)
    let S := Real.sqrt (1-t^2)
    let Z := mixedSignTable c d t
    (∀ p q, Complex.normSq (Z p q) = 1) ∧
      ‖tableMean Z‖^2 = (c*d*t)^2 + (A*B*S)^2 ∧
      rowVisibility Z = max (d*t) (B*S) ∧
      colVisibility Z = max (c*t) (A*S) := by
  dsimp only
  set A := Real.sqrt (1-c^2) with hA
  set B := Real.sqrt (1-d^2) with hB
  set S := Real.sqrt (1-t^2) with hS
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hrow (p : Bool) : rowMean (mixedSignTable c d t) p =
      signedUnit c p * ((d*t-(if p then -(B*S) else B*S) : ℝ) : ℂ) := by
    cases p <;> apply Complex.ext <;>
      simp [rowMean,mixedSignTable,signedUnit,hB,hS,Complex.mul_re,Complex.mul_im] <;> ring
  have hcol (q : Bool) : colMean (mixedSignTable c d t) q =
      signedUnit d q * ((c*t-(if q then -(A*S) else A*S) : ℝ) : ℂ) := by
    cases q <;> apply Complex.ext <;>
      simp [colMean,mixedSignTable,signedUnit,hA,hS,Complex.mul_re,Complex.mul_im] <;> ring
  refine ⟨?_,?_,?_,?_⟩
  · intro p q
    simp [mixedSignTable,Complex.normSq_mul,signedUnit_normSq c hc hc1,
      signedUnit_normSq d hd hd1,signedUnit_normSq t ht ht1]
  · have hm : tableMean (mixedSignTable c d t) =
        (⟨c*d*t,-(A*B*S)⟩ : ℂ) := by
      unfold tableMean
      rw [hrow,hrow]
      apply Complex.ext <;>
        simp [signedUnit,hA,Complex.mul_re,Complex.mul_im] <;> ring
    rw [hm,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  · unfold rowVisibility
    rw [hrow,hrow,norm_mul,norm_mul,signedUnit_norm c hc hc1,signedUnit_norm c hc hc1]
    simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,Complex.norm_real,Real.norm_eq_abs,sub_neg_eq_add]
    rw [add_comm]
    exact abs_pair_mean (d*t) (B*S) (mul_nonneg hd ht) (mul_nonneg hB0 hS0)
  · unfold colVisibility
    rw [hcol,hcol,norm_mul,norm_mul,signedUnit_norm d hd hd1,signedUnit_norm d hd hd1]
    simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,Complex.norm_real,Real.norm_eq_abs,sub_neg_eq_add]
    rw [add_comm]
    exact abs_pair_mean (c*t) (A*S) (mul_nonneg hc ht) (mul_nonneg hA0 hS0)

/-- Exact above-split three-order phase table. At the boundary y=u
    an intermediate-value argument on the row term avoids a compactness
    or subsequence argument. -/
theorem above_split_table_existence (y u v : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hylo : u*v ≤ y) (hyhi : y ≤ u) :
    ∃ Z : SignTable, (∀ p q, Complex.normSq (Z p q) = 1) ∧
      ‖tableMean Z‖ = y ∧ rowVisibility Z = u ∧ colVisibility Z = v := by
  have hv0 := hu.trans huv
  have hu1 := huv.trans hv
  have hy0 := (mul_nonneg hu hv0).trans hylo
  by_cases hvz : v=0
  · have huz : u=0 := le_antisymm (hvz ▸ huv) hu
    have hyz : y=0 := le_antisymm (huz ▸ hyhi) hy0
    obtain ⟨hunit,hm,hr,hc⟩ := mixed_sign_table_properties 0 0 1
      le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
    refine ⟨mixedSignTable 0 0 1,hunit,?_,?_,?_⟩
    · rw [hyz]
      have hsq : ‖tableMean (mixedSignTable 0 0 1)‖^2=0 := by simpa using hm
      nlinarith [norm_nonneg (tableMean (mixedSignTable 0 0 1))]
    · simpa [huz] using hr
    · simpa [hvz] using hc
  · have hvp : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hvz)
    let c := fun t : ℝ => v/t
    let d := fun t : ℝ => u/t
    let A := fun t : ℝ => Real.sqrt (1-(c t)^2)
    let B := fun t : ℝ => Real.sqrt (1-(d t)^2)
    let S := fun t : ℝ => Real.sqrt (1-t^2)
    let g := fun t : ℝ => B t*S t
    let f := fun t : ℝ => (c t*d t*t)^2 + (A t*B t*S t)^2
    have hbounds (t : ℝ) (ht : t ∈ Set.Icc v 1) :
        0 ≤ c t ∧ c t ≤ 1 ∧ 0 ≤ d t ∧ d t ≤ 1 ∧ 0 < t := by
      have hp := hvp.trans_le ht.1
      exact ⟨div_nonneg hv0 hp.le,(div_le_one hp).mpr ht.1,
        div_nonneg hu hp.le,(div_le_one hp).mpr (huv.trans ht.1),hp⟩
    have hid (t : ℝ) (ht : t ∈ Set.Icc v 1) :
        f t - u^2 = (A t)^2 * ((g t)^2-u^2) := by
      obtain ⟨hc,hc1,hd,hd1,hp⟩ := hbounds t ht
      have ha : (A t)^2=1-(c t)^2 := Real.sq_sqrt (by nlinarith)
      have hdu : d t*t=u := div_mul_cancel₀ _ hp.ne'
      calc
        f t-u^2 = (c t*u)^2 + (A t*g t)^2-u^2 := by
          unfold f g
          rw [mul_assoc (c t),hdu,mul_assoc (A t)]
        _ = (A t)^2*((g t)^2-u^2) := by
          linear_combination (u^2)*(ha)
    have hfv : f v = u^2 := by
      have hcv : c v=1 := div_self hvz
      have hav : A v=0 := by simp [A,hcv]
      have hi := hid v ⟨le_rfl,hv⟩
      rw [hav] at hi
      nlinarith
    have hf1 : f 1 = (u*v)^2 := by
      simp [f,c,d,S,mul_comm]
    have hg1 : g 1=0 := by simp [g,S]
    have hccont : ContinuousOn c (Set.Icc v 1) :=
      continuousOn_const.div continuousOn_id (fun t ht => (hvp.trans_le ht.1).ne')
    have hdcont : ContinuousOn d (Set.Icc v 1) :=
      continuousOn_const.div continuousOn_id (fun t ht => (hvp.trans_le ht.1).ne')
    have hAcont : ContinuousOn A (Set.Icc v 1) :=
      (continuousOn_const.sub (hccont.pow 2)).sqrt
    have hBcont : ContinuousOn B (Set.Icc v 1) :=
      (continuousOn_const.sub (hdcont.pow 2)).sqrt
    have hScont : ContinuousOn S (Set.Icc v 1) :=
      (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt
    have hgcont : ContinuousOn g (Set.Icc v 1) := hBcont.mul hScont
    have hfcont : ContinuousOn f (Set.Icc v 1) :=
      (((hccont.mul hdcont).mul continuousOn_id).pow 2).add
        (((hAcont.mul hBcont).mul hScont).pow 2)
    have htchoose : ∃ t ∈ Set.Icc v 1, f t=y^2 ∧ g t≤u := by
      by_cases he : y=u
      · by_cases hgv : g v≤u
        · exact ⟨v,⟨le_rfl,hv⟩,by rw [hfv,he],hgv⟩
        · obtain ⟨t,ht,htg⟩ := intermediate_value_Icc' hv hgcont
            (show u ∈ Set.Icc (g 1) (g v) from ⟨by simpa [hg1] using hu,le_of_not_ge hgv⟩)
          have ht' := hid t ht
          rw [htg] at ht'
          exact ⟨t,ht,by rw [he]; nlinarith,htg.le⟩
      · have hylt : y<u := lt_of_le_of_ne hyhi he
        obtain ⟨t,ht,htf⟩ := intermediate_value_Icc' hv hfcont
          (show y^2 ∈ Set.Icc (f 1) (f v) from by
            rw [hf1,hfv]
            constructor
            · exact pow_le_pow_left₀ (mul_nonneg hu hv0) hylo _
            · exact pow_le_pow_left₀ hy0 hyhi _)
        have htlt : v<t := by
          by_contra! h
          have htv : t=v := le_antisymm h ht.1
          rw [htv,hfv] at htf
          nlinarith
        have hc1 : c t<1 := (div_lt_one (hvp.trans htlt)).mpr htlt
        have hc0 := (hbounds t ht).1
        have hApos : 0 < A t := Real.sqrt_pos_of_pos (by nlinarith)
        have hiden := hid t ht
        rw [htf] at hiden
        have hg0 : 0 ≤ g t := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hgle : g t≤u := by
          by_contra! h
          have hn : 0 ≤ (A t)^2 * ((g t)^2-u^2) :=
            mul_nonneg (sq_nonneg _) (by nlinarith)
          nlinarith
        exact ⟨t,ht,htf,hgle⟩
    obtain ⟨t,ht,htf,htg⟩ := htchoose
    obtain ⟨hc,hc1,hd,hd1,hp⟩ := hbounds t ht
    have hc' : c t*t=v := div_mul_cancel₀ _ hp.ne'
    have hd' : d t*t=u := div_mul_cancel₀ _ hp.ne'
    have hAB : A t≤B t := by
      have hdc : d t≤c t := div_le_div_of_nonneg_right huv hp.le
      apply Real.sqrt_le_sqrt
      nlinarith
    have hAS : A t*S t≤v :=
      ((mul_le_mul_of_nonneg_right hAB (Real.sqrt_nonneg _)).trans htg).trans huv
    obtain ⟨hunit,hm,hr,hcol⟩ := mixed_sign_table_properties (c t) (d t) t
      hc hc1 hd hd1 hp.le ht.2
    change ‖tableMean (mixedSignTable (c t) (d t) t)‖^2 = f t at hm
    rw [htf] at hm
    change rowVisibility _ = max (d t*t) (g t) at hr
    change colVisibility _ = max (c t*t) (A t*S t) at hcol
    rw [hd',max_eq_left htg] at hr
    rw [hc',max_eq_left hAS] at hcol
    exact ⟨_,hunit,by nlinarith [norm_nonneg (tableMean (mixedSignTable (c t) (d t) t))],hr,hcol⟩

/-- Exhaustive numerical three-block construction: either an
    independent singleton/pair allocation or a coupled sign table;
    the physical support optimization is still a separate theorem. -/
theorem numeric_three_region (y u v : ℝ)
    (hy : 0 ≤ y) (hyu : y ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (∃ a d c : ℝ, 0 ≤ a ∧ a ≤ d ∧ d ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
      y = a*c ∧ u = max a (d*c) ∧ v = max d c) ∨
    (∃ Z : SignTable, (∀ p q, Complex.normSq (Z p q) = 1) ∧
      ‖tableMean Z‖ = y ∧ rowVisibility Z = u ∧ colVisibility Z = v) := by
  by_cases h : y≤u*v
  · exact Or.inl ((split_three_profile_iff y u v hy hyu huv hv).mpr h)
  · exact Or.inr (above_split_table_existence y u v (hy.trans hyu) huv hv
      (le_of_not_ge h) hyu)

/-- A strictly coupled triple: constant one-half visibility cannot be
    attained by a singleton/pair budget factorization. -/
theorem strict_coupled_half_profile :
    (∃ Z : SignTable, (∀ p q, Complex.normSq (Z p q) = 1) ∧
      ‖tableMean Z‖ = 1/2 ∧ rowVisibility Z = 1/2 ∧ colVisibility Z = 1/2) ∧
    ¬ (∃ a d c : ℝ, 0 ≤ a ∧ a ≤ d ∧ d ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
      (1/2 : ℝ) = a*c ∧ (1/2 : ℝ) = max a (d*c) ∧ (1/2 : ℝ) = max d c) := by
  constructor
  · exact above_split_table_existence (1/2) (1/2) (1/2)
      (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
  · intro h
    have h' := (split_three_profile_iff (1/2) (1/2) (1/2)
      (by norm_num) le_rfl le_rfl (by norm_num)).mp h
    norm_num at h'

end Nightfall.Recoverability
