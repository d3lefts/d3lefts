import GEOptimize
import GSPPredictive

namespace Nightfall.GSP.Information

open Finset Real Nightfall.GEv6
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

def prodMass (p : (i : I) → X i → ℝ) (x : Plant X) : ℝ :=
  ∏ i, p i (x i)

def ProductLaw (q : Plant X → ℝ) : Prop :=
  ∃ p : (i : I) → X i → ℝ,
    (∀ i x,0≤p i x) ∧ (∀ i,∑ x,p i x=1) ∧ q=prodMass p

noncomputable def wyner (p : Plant X → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ G : Generator ProductLaw p, G.cost=v}

noncomputable def conditionalWyner {Y : Type} [Fintype Y] [DecidableEq Y]
    (y : Plant X → Y) (p : Plant X → ℝ) : ℝ :=
  ∑ k, sliceMass y p k * wyner (conditionalMass y p k)

theorem prodMass_sum (p : (i : I) → X i → ℝ) :
    (∑ x : Plant X,prodMass p x)=∏ i,∑ a,p i a := by
  unfold prodMass
  rw [← Fintype.piFinset_univ,← Finset.prod_univ_sum]

theorem component_positive (p : Plant X → ℝ)
    (G : Generator ProductLaw p) (t : Fin G.n)
    (hw : 0<G.w t) (x : Plant X) (hx : 0<G.Q t x) : 0<p x := by
  have hle : G.w t*G.Q t x ≤ ∑ s,G.w s*G.Q s x :=
    Finset.single_le_sum (fun s _ => mul_nonneg (G.w_nonneg s) (G.Q_nonneg s x))
      (mem_univ t)
  rw [← congrFun G.output x]
  exact (mul_pos hw hx).trans_le hle

def hybrid (S : Finset I) (x y : Plant X) : Plant X :=
  fun i => if i∈S then y i else x i

theorem product_hybrid_positive (q : Plant X → ℝ) (hq : ProductLaw q)
    (S : Finset I) (x y : Plant X) (hx : 0<q x) (hy : 0<q y) :
    0<q (hybrid S x y) := by
  obtain ⟨p,hp,_,rfl⟩ := hq
  have hpos (z : Plant X) (hz : 0<prodMass p z) (i : I) : 0<p i (z i) := by
    by_contra! hn
    have he := le_antisymm hn (hp i (z i))
    unfold prodMass at hz
    rw [Finset.prod_eq_zero (mem_univ i) he] at hz
    exact (lt_irrefl 0) hz
  apply Finset.prod_pos
  intro i hi
  by_cases h : i∈S
  · simpa [hybrid,h] using hpos y hy i
  · simpa [hybrid,h] using hpos x hx i

/-- A label which cannot change along a supported one-coordinate move
is determined by every positive product latent. This is the actual
rectangle support argument, including zeros in the input law. -/
theorem common_on_product_rows {Z : Type} (p : Plant X → ℝ) (z : Plant X → Z)
    (hmove : ∀ x y, 0<p x → 0<p y → (∃ i,∀ j,j≠i → x j=y j) → z x=z y)
    (G : Generator ProductLaw p) :
    ∃ c : Fin G.n → Z, ∀ t x,G.w t*G.Q t x≠0 → z x=c t := by
  classical
  have hn : ∀ t,∃ x,0<G.Q t x := by
    intro t
    by_contra! h
    have he : (∑ x,G.Q t x)≤0 := Finset.sum_nonpos (fun x _ => h x)
    rw [G.Q_total] at he
    norm_num at he
  choose a ha using hn
  refine ⟨fun t => z (a t),?_⟩
  intro t x hx
  have hw : 0<G.w t := lt_of_le_of_ne (G.w_nonneg t) (fun h => hx (by rw [←h,zero_mul]))
  have hqx : 0<G.Q t x := lt_of_le_of_ne (G.Q_nonneg t x) (fun h => hx (by rw [←h,mul_zero]))
  have hs : ∀ S : Finset I,0<p (hybrid S x (a t)) :=
    fun S => component_positive p G t hw _ (product_hybrid_positive _ (G.Q_allowed t) S x (a t) hqx (ha t))
  have he : ∀ S : Finset I,z x=z (hybrid S x (a t)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hh : hybrid ∅ x (a t) = x := by
        funext j
        simp [hybrid]
      rw [hh]
    | @insert i S hi ih =>
      rw [ih]
      apply hmove _ _ (hs S) (hs (insert i S))
      exact ⟨i,fun j hj => by simp [hybrid,Finset.mem_insert,hj]⟩
  have hu : hybrid univ x (a t) = a t := by
    funext j
    simp [hybrid]
  exact (he univ).trans (congrArg z hu)

noncomputable def point (x : Plant X) : Plant X → ℝ :=
  fun y => if y=x then 1 else 0

theorem point_allowed (x : Plant X) : ProductLaw (point x) := by
  classical
  refine ⟨fun i a => if a=x i then 1 else 0,?_,?_,?_⟩
  · intro i a
    change 0 ≤ (if a = x i then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · intro i; simp
  · funext y
    by_cases h : y=x
    · subst y; simp [point,prodMass]
    · have hn : ∃ i,y i≠x i := by
        by_contra! hh
        exact h (funext hh)
      obtain ⟨i,hi⟩ := hn
      unfold point prodMass
      rw [if_neg h,Finset.prod_eq_zero (mem_univ i) (if_neg hi)]

theorem point_entropy (x : Plant X) : entropy (point x)=0 := by
  classical
  unfold entropy point
  apply Finset.sum_eq_zero
  intro y hy
  split_ifs <;> simp

/-- Shannon concavity in the precise form needed for a finite generator.
This uses Jensen on negMulLog, including zero probability. -/
theorem entropy_mixture_ge {T : Type} [Fintype T] (w : T → ℝ)
    (Q : T → Plant X → ℝ) (hw : ∀ t,0≤w t) (hw1 : ∑ t,w t=1)
    (hQ : ∀ t x,0≤Q t x) :
    (∑ t,w t*entropy (Q t))≤entropy (mixture w Q) := by
  classical
  unfold entropy mixture
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  have hc : ConcaveOn ℝ (Set.Ici (0:ℝ)) Real.negMulLog := by exact?
  have hm : ∀ t∈(Finset.univ : Finset T),Q t x∈Set.Ici (0:ℝ) :=
    fun t _ => hQ t x
  exact hc.le_map_sum (fun t _ => hw t) hw1 hm

theorem generator_nonnegative (p : Plant X → ℝ) (G : Generator ProductLaw p) :
    0≤G.cost := by
  unfold Generator.cost generatorInfo
  exact sub_nonneg.mpr (entropy_mixture_ge G.w G.Q G.w_nonneg G.w_total G.Q_nonneg)

/-- Point-mass decomposition gives a valid generator with cost H(X). -/
theorem point_generator (p : Plant X → ℝ) (hp : ∀ x,0≤p x)
    (hp1 : ∑ x,p x=1) : ∃ G : Generator ProductLaw p,G.cost=entropy p := by
  classical
  have hout : mixture p point=p := by
    funext x
    unfold mixture point
    simp
  obtain ⟨G,hG⟩ := finite_generator_of_mixture ProductLaw p p point hp hp1
    (by intro t x; unfold point; split_ifs <;> norm_num)
    (by intro t; simp [point]) point_allowed hout
  refine ⟨G,?_⟩
  rw [hG]
  simp [generatorInfo,hout,point_entropy]

theorem wyner_le_entropy (p : Plant X → ℝ) (hp : ∀ x,0≤p x)
    (hp1 : ∑ x,p x=1) : wyner p≤entropy p := by
  obtain ⟨G,hG⟩ := point_generator p hp hp1
  apply csInf_le
  · exact ⟨0,by rintro v ⟨H,rfl⟩; exact generator_nonnegative p H⟩
  · exact ⟨G,hG⟩

/-- For any product generator, a common label forced on positive
components pays its full entropy. The proof uses the exact conditional
mixture split and Jensen, not a numerical or rank definition of Wyner. -/
theorem common_label_lower {Z : Type} [Fintype Z] [DecidableEq Z]
    (p : Plant X → ℝ) (z : Plant X → Z)
    (G : Generator ProductLaw p) (c : Fin G.n → Z)
    (hs : ∀ t x,G.w t*G.Q t x≠0 → z x=c t) :
    entropy (sliceMass z p)≤G.cost := by
  have hl := common_component_law z c G.w G.Q G.Q_total hs
  rw [G.output] at hl
  have h := fixed_generator_component_split z c G.w G.Q G.w_nonneg G.Q_nonneg G.Q_total hs
  change G.cost = _ at h
  rw [←hl] at h
  rw [h]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro k hk
  have hmass := slice_nonneg z p (by
    intro x
    rw [←congrFun G.output x]
    exact Finset.sum_nonneg (fun t _ => mul_nonneg (G.w_nonneg t) (G.Q_nonneg t x))) k
  apply mul_nonneg hmass
  by_cases hz : sliceMass c G.w k=0
  · unfold generatorInfo
    have he : conditionalMass c G.w k=0 := by
      funext t; simp [conditionalMass,hz]
    simp [he,mixture,entropy]
  · unfold generatorInfo
    apply sub_nonneg.mpr
    exact entropy_mixture_ge _ G.Q (conditional_nonneg c G.w G.w_nonneg k)
      (conditional_total c G.w k hz) G.Q_nonneg

/-- A sufficient and necessary optimization mechanism for the affine
case: every product latent fixes the local label, and conditioning on
that label produces a product row. Empty label cells are harmless. -/
theorem wyner_common_label {Z : Type} [Fintype Z] [DecidableEq Z]
    (p : Plant X → ℝ) (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (z : Plant X → Z)
    (hmove : ∀ x y,0<p x → 0<p y → (∃ i,∀ j,j≠i → x j=y j) → z x=z y)
    (hprod : ∀ k,0<sliceMass z p k → ProductLaw (conditionalMass z p k)) :
    wyner p=entropy (sliceMass z p) := by
  classical
  have hne : ∃ x : Plant X,0<p x := by
    by_contra! h
    have he := Finset.sum_nonpos (fun x (_ : x∈univ) => h x)
    rw [hp1] at he
    norm_num at he
  obtain ⟨x0,hx0⟩ := hne
  let w := sliceMass z p
  let Q : Z → Plant X → ℝ := fun k =>
    if 0<w k then conditionalMass z p k else point x0
  have hw0 : ∀ k,0≤w k := slice_nonneg z p hp
  have hw1 : ∑ k,w k=1 := (slice_mass_total z p).trans hp1
  have hQ0 : ∀ k x,0≤Q k x := by
    intro k x
    by_cases hk : 0<w k
    · simpa [Q,hk] using conditional_nonneg z p hp k x
    · simp [Q,hk,point]
      split_ifs <;> norm_num
  have hQ1 : ∀ k,∑ x,Q k x=1 := by
    intro k
    by_cases hk : 0<w k
    · simpa [Q,hk] using conditional_total z p k hk.ne'
    · simp [Q,hk,point]
  have hA : ∀ k,ProductLaw (Q k) := by
    intro k
    by_cases hk : 0<w k
    · simpa [Q,hk] using hprod k hk
    · simpa [Q,hk] using point_allowed x0
  have hrow (k : Z) (x : Plant X) : w k*Q k x=if z x=k then p x else 0 := by
    by_cases hk : 0<w k
    · simpa [Q,hk,w] using slice_times_conditional z p hp k x
    · have hz : w k=0 := le_antisymm (le_of_not_gt hk) (hw0 k)
      rw [hz,zero_mul]
      exact (slice_zero_atom z p hp k hz x).symm
  have hout : mixture w Q=p := by
    funext x
    unfold mixture
    simp_rw [hrow]
    simp
  have hE : (∑ k,w k*entropy (Q k)) =
      ∑ k,w k*entropy (conditionalMass z p k) := by
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : 0<w k
    · simp [Q,h]
    · rw [show w k=0 from le_antisymm (le_of_not_gt h) (hw0 k)]
      simp
  obtain ⟨G,hG⟩ := finite_generator_of_mixture ProductLaw p w Q hw0 hw1 hQ0 hQ1 hA hout
  have hcost : G.cost=entropy w := by
    rw [hG]
    unfold generatorInfo
    rw [hout,hE,entropy_coarsening z p hp]
    ring
  unfold wyner
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨G,hcost⟩
  · rintro v ⟨H,rfl⟩
    obtain ⟨c,hc⟩ := common_on_product_rows p z hmove H
    exact common_label_lower p z H c hc

/-- If the support has no nontrivial one-coordinate move, the common
label can be the full supported tuple. Then every product row is a point
mass and Wyner equals entropy. -/
theorem rectangle_singleton_sufficient (p : Plant X → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (h : ∀ x y,0<p x → 0<p y → (∃ i,∀ j,j≠i → x j=y j) → x=y) :
    wyner p=entropy p := by
  classical
  have hs : sliceMass (id : Plant X → Plant X) p=p := by
    funext x
    simp [sliceMass]
  calc
    wyner p = entropy (sliceMass (id : Plant X → Plant X) p) := ?_
    _ = entropy p := congrArg entropy hs
  apply wyner_common_label p hp hp1 id h
  intro k hk
  have he : conditionalMass (id : Plant X → Plant X) p k=point k := by
    funext x
    unfold conditionalMass point
    rw [hs]
    by_cases hx : x=k
    · subst x
      simp [show p k≠0 from by simpa [hs] using hk.ne']
    · simp [hx]
  rw [he]
  exact point_allowed k

/-- Independent local input distributions stay product after conditioning
on the tuple of separate local labels. This discharges the achievability
hypothesis of the affine Wyner theorem, even with zero input masses. -/
theorem separate_labels_product {Z : I → Type}
    [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]
    (p : (i : I) → X i → ℝ) (hp : ∀ i x,0≤p i x)
    (z : (i : I) → X i → Z i) (k : Plant Z)
    (hk : 0<sliceMass (fun x i => z i (x i)) (prodMass p) k) :
    ProductLaw (conditionalMass (fun x i => z i (x i)) (prodMass p) k) := by
  classical
  let p' : (i : I) → X i → ℝ := fun i x => if z i x=k i then p i x else 0
  have hterm (x : Plant X) :
      (if (fun i => z i (x i))=k then prodMass p x else 0)=prodMass p' x := by
    by_cases h : (fun i => z i (x i))=k
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro i hi
      simp [p',congrFun h i]
    · rw [if_neg h]
      have he : ∃ i,z i (x i)≠k i := by
        by_contra! h'
        exact h (funext h')
      obtain ⟨i,hi⟩ := he
      symm
      exact Finset.prod_eq_zero (mem_univ i) (by simp [p',hi])
  have hm : sliceMass (fun x i => z i (x i)) (prodMass p) k=
      ∏ i,sliceMass (z i) (p i) (k i) := by
    unfold sliceMass
    simp_rw [hterm]
    exact prodMass_sum p'
  have hpos : ∀ i,0<sliceMass (z i) (p i) (k i) := by
    intro i
    by_contra! h
    have hz := le_antisymm h (slice_nonneg (z i) (p i) (hp i) (k i))
    rw [hm,Finset.prod_eq_zero (mem_univ i) hz] at hk
    exact (lt_irrefl 0) hk
  refine ⟨fun i => conditionalMass (z i) (p i) (k i),
    fun i => conditional_nonneg (z i) (p i) (hp i) (k i),
    fun i => conditional_total (z i) (p i) (k i) (hpos i).ne',?_⟩
  funext x
  unfold conditionalMass
  rw [hterm,hm]
  change (∏ i,p' i (x i))/(∏ i,sliceMass (z i) (p i) (k i)) =
    ∏ i,p' i (x i)/sliceMass (z i) (p i) (k i)
  rw [Finset.prod_div_distrib]

end Nightfall.GSP.Information
