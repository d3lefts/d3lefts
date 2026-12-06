import GSPFano
import GSPRelabel

namespace Nightfall.GSP.Arms

open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.Fano
open scoped BigOperators

abbrev Word := Bool → Bool

def origin : Word := fun _ => false
def armA : Word := fun i => !i
def armB : Word := fun i => i
def corner : Word := fun _ => true

theorem four_words : (Finset.univ : Finset Word)={origin,armA,armB,corner} := by
  decide

theorem sum_four {R : Type} [AddCommMonoid R] (f : Word → R) :
    ∑ x,f x=f origin+f armA+f armB+f corner := by
  rw [four_words]
  have h1 : origin∉({armA,armB,corner}:Finset Word) := by decide
  have h2 : armA∉({armB,corner}:Finset Word) := by decide
  have h3 : armB∉({corner}:Finset Word) := by decide
  rw [Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_insert h3,Finset.sum_singleton]
  abel

def law (p0 pA pB : ℝ) : Word → ℝ :=
  fun x => if x=origin then p0 else if x=armA then pA else if x=armB then pB else 0

theorem law_origin (p0 pA pB : ℝ) : law p0 pA pB origin=p0 := by simp [law]
theorem law_a (p0 pA pB : ℝ) : law p0 pA pB armA=pA := by
  have h : armA≠origin := by decide
  simp [law,h]
theorem law_b (p0 pA pB : ℝ) : law p0 pA pB armB=pB := by
  have h1 : armB≠origin := by decide
  have h2 : armB≠armA := by decide
  simp [law,h1,h2]
theorem law_corner (p0 pA pB : ℝ) : law p0 pA pB corner=0 := by
  have h1 : corner≠origin := by decide
  have h2 : corner≠armA := by decide
  have h3 : corner≠armB := by decide
  simp [law,h1,h2,h3]

theorem law_total (p0 pA pB : ℝ) (h : p0+pA+pB=1) :
    ∑ x,law p0 pA pB x=1 := by
  rw [sum_four,law_origin,law_a,law_b,law_corner,add_zero]
  exact h

theorem law_nonneg (p0 pA pB : ℝ) (h0 : 0≤p0) (hA : 0≤pA) (hB : 0≤pB) :
    ∀ x,0≤law p0 pA pB x := by
  intro x
  unfold law
  split_ifs <;> linarith

theorem law_entropy (p0 pA pB : ℝ) :
    entropy (law p0 pA pB)=Real.negMulLog p0+Real.negMulLog pA+Real.negMulLog pB := by
  unfold entropy
  rw [sum_four,law_origin,law_a,law_b,law_corner,Real.negMulLog_zero,add_zero]

/-- Product laws satisfy the 2×2 rank-one identity. A zero upper-right
corner forces at least one entire arm to have zero probability. -/
theorem product_rank_one (q : Word → ℝ) (hq : ProductLaw q) :
    q origin*q corner=q armA*q armB := by
  obtain ⟨p,hp,hp1,rfl⟩ := hq
  unfold prodMass
  simp [Fintype.prod_bool,origin,armA,armB,corner]
  ring

theorem arm_row_entropy (q : Word → ℝ) (hq : ProductLaw q)
    (h1 : ∑ x,q x=1) (hcorner : q corner=0) :
    entropy q=binaryEntropy (q origin) := by
  have h := product_rank_one q hq
  rw [hcorner,mul_zero] at h
  have ht := h1
  rw [sum_four,hcorner,add_zero] at ht
  unfold entropy binaryEntropy
  rw [sum_four,hcorner,Real.negMulLog_zero,add_zero]
  rcases mul_eq_zero.mp h.symm with ha|hb
  · have hb' : q armB=1-q origin := by linarith
    rw [ha,hb',Real.negMulLog_zero,add_zero]
  · have ha' : q armA=1-q origin := by linarith
    rw [hb,ha',Real.negMulLog_zero,add_zero]

noncomputable def armRow (p0 : ℝ) (a : Bool) : Word → ℝ :=
  if a then law p0 (1-p0) 0 else law p0 0 (1-p0)

theorem armRow_allowed (p0 : ℝ) (h0 : 0≤p0) (h1 : p0≤1) (a : Bool) :
    ProductLaw (armRow p0 a) := by
  classical
  let p : Bool → Bool → ℝ := fun i v =>
    if i=!a then (if v then 1-p0 else p0) else if v then 0 else 1
  refine ⟨p,?_,?_,?_⟩
  · intro i v
    unfold p
    split_ifs <;> linarith
  · intro i
    by_cases hi : i=!a
    · simp [p,hi,Fintype.sum_bool]
    · simp [p,hi,Fintype.sum_bool]
  · funext x
    have hx : x=origin ∨ x=armA ∨ x=armB ∨ x=corner := by
      have h := Finset.mem_univ x
      rw [four_words] at h
      simpa using h
    rcases hx with h|h|h|h <;> subst x <;> cases a <;>
      simp [armRow,law_origin,law_a,law_b,law_corner,prodMass,Fintype.prod_bool,
        p,origin,armA,armB,corner]

/-- Exact multivariate Wyner value on the three-atom L-shaped law.
For every positive product latent the row entropy is h(p0_t).
Concavity bounds the average, and an explicit two-arm mixture attains it. -/
theorem arm_wyner (p0 pA pB : ℝ) (h0 : 0≤p0) (h0' : p0<1)
    (hA : 0≤pA) (hB : 0≤pB) (hs : p0+pA+pB=1) :
    wyner (law p0 pA pB)=entropy (law p0 pA pB)-binaryEntropy p0 := by
  classical
  let p := law p0 pA pB
  have hp : ∀ x,0≤p x := law_nonneg p0 pA pB h0 hA hB
  have hp1 : ∑ x,p x=1 := law_total p0 pA pB hs
  have lower (G : Generator ProductLaw p) :
      entropy p-binaryEntropy p0≤G.cost := by
    have hrow : ∀ t,G.w t*entropy (G.Q t)=G.w t*binaryEntropy (G.Q t origin) := by
      intro t
      by_cases ht : G.w t=0
      · simp [ht]
      · have hpos : 0<G.w t := lt_of_le_of_ne (G.w_nonneg t) (Ne.symm ht)
        have hz : G.Q t corner=0 := by
          by_contra hn
          have hq : 0<G.Q t corner :=
            lt_of_le_of_ne (G.Q_nonneg t corner) (Ne.symm hn)
          have he := component_positive p G t hpos corner hq
          change 0<law p0 pA pB corner at he
          rw [law_corner] at he
          exact (lt_irrefl 0) he
        rw [arm_row_entropy _ (G.Q_allowed t) (G.Q_total t) hz]
    have hJ := (fano_concave 2).le_map_sum (t := Finset.univ) (p := fun t => G.Q t origin)
      (fun t _ => G.w_nonneg t) G.w_total
      (fun t _ => show G.Q t origin∈Set.Icc (0:ℝ) 1 from
        ⟨G.Q_nonneg t origin,mass_le_one _ (G.Q_nonneg t) (G.Q_total t) origin⟩)
    have hm : ∑ t,G.w t*G.Q t origin=p0 := by
      change mixture G.w G.Q origin=p0
      rw [G.output]
      exact law_origin _ _ _
    simp only [smul_eq_mul,fanoTerm,Nat.reduceSub,Nat.cast_one,Real.log_one,mul_zero,add_zero] at hJ
    rw [hm] at hJ
    unfold Generator.cost generatorInfo
    rw [G.output]
    simp_rw [hrow]
    linarith
  let w : Bool → ℝ := fun a => if a then pA/(1-p0) else pB/(1-p0)
  let Q : Bool → Word → ℝ := armRow p0
  have hw0 : ∀ a,0≤w a := by intro a; cases a <;> simp [w,div_nonneg,hA,hB,sub_nonneg.mpr h0'.le]
  have hw1 : ∑ a,w a=1 := by
    rw [Fintype.sum_bool]
    simp only [w,Bool.false_eq_true,if_false,if_true]
    have h : 1-p0≠0 := by linarith
    field_simp [h]
    linarith
  have hQ0 : ∀ a x,0≤Q a x := by
    intro a x
    cases a <;> apply law_nonneg <;> linarith
  have hQ1 : ∀ a,∑ x,Q a x=1 := by intro a; cases a <;> apply law_total <;> ring
  have hAllowed : ∀ a,ProductLaw (Q a) := armRow_allowed p0 h0 h0'.le
  have hout : mixture w Q=p := by
    funext x
    unfold mixture
    rw [Fintype.sum_bool]
    have hx : x=origin ∨ x=armA ∨ x=armB ∨ x=corner := by
      have h := Finset.mem_univ x
      rw [four_words] at h
      simpa using h
    have hn : 1-p0≠0 := by linarith
    rcases hx with h|h|h|h <;> subst x <;>
      simp [p,w,Q,armRow,law_origin,law_a,law_b,law_corner] <;>
      field_simp [hn] <;> nlinarith
  have hE : ∀ a,entropy (Q a)=binaryEntropy p0 := by
    intro a
    have hz : Q a corner=0 := by cases a <;> simp [Q,armRow,law_corner]
    rw [arm_row_entropy _ (hAllowed a) (hQ1 a) hz]
    cases a <;> simp [Q,armRow,law_origin]
  obtain ⟨G,hG⟩ := finite_generator_of_mixture ProductLaw p w Q hw0 hw1 hQ0 hQ1 hAllowed hout
  have hcost : G.cost=entropy p-binaryEntropy p0 := by
    rw [hG]
    unfold generatorInfo
    rw [hout]
    simp_rw [hE,←Finset.sum_mul,hw1,one_mul]
  unfold wyner
  apply IsLeast.csInf_eq
  exact ⟨⟨G,hcost⟩,by rintro v ⟨H,rfl⟩; exact lower H⟩

/-- Proposition 7.3's exact conditional Wyner formula on the zero-product
fiber, before the independent center and conditional a-refinement are
restored. The scalar s is the probability that the microscopic a is zero. -/
theorem zero_product_arm_value (s : ℝ) (hs : 0<s) (hs' : s<1) :
    ((1+s)/2)*wyner (law (s/(1+s)) ((1-s)/(1+s)) (s/(1+s))) =
      binaryEntropy s/2 := by
  have hd : 0<1+s := by linarith
  let p0 := s/(1+s)
  let pA := (1-s)/(1+s)
  let pB := s/(1+s)
  have h0 : 0≤p0 := div_nonneg hs.le hd.le
  have h0' : p0<1 := (div_lt_iff₀ hd).mpr (by linarith)
  have hA : 0≤pA := div_nonneg (by linarith) hd.le
  have hB : 0≤pB := h0
  have ht : p0+pA+pB=1 := by
    dsimp [p0,pA,pB]
    field_simp [hd.ne']
    ring
  change ((1+s)/2)*wyner (law p0 pA pB)=_
  rw [arm_wyner p0 pA pB h0 h0' hA hB ht,law_entropy]
  have hA' : pA=(1-p0)*(1-s) := by
    dsimp [pA,p0]
    field_simp [hd.ne']
    ring
  have hB' : pB=(1-p0)*s := by
    dsimp [pB,p0]
    field_simp [hd.ne']
    ring
  rw [hA',hB',Real.negMulLog_mul,Real.negMulLog_mul]
  unfold binaryEntropy
  have hm : ((1+s)/2)*(1-p0)=1/2 := by
    dsimp [p0]
    field_simp [hd.ne']
    ring
  calc
    _ = ((1+s)/2)*(1-p0)*(Real.negMulLog s+Real.negMulLog (1-s)) := by ring
    _ = _ := by rw [hm]; ring

end Nightfall.GSP.Arms
