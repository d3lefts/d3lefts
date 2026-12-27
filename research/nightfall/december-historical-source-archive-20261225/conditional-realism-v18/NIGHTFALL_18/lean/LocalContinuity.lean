import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Alternative nested closed slice proof of automatic local boundedness.
E models smooth tests on one fixed compact ball. W r models tests with
support in a smaller ball. No continuity of N, C or D is an input.
-/

namespace LocalContinuity
open Filter Topology
variable {E R : Type*} [AddCommGroup E] [MetricSpace E]
  [IsTopologicalAddGroup E] [CompleteSpace E]
variable (W : R → AddSubgroup E)
variable (closed : ∀ r, IsClosed (W r : Set E))
variable (inv : ∀ x y : E, dist (x+y) x = dist y 0)

def boundedNear (r : R) (N : E → ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∃ B : ℝ, ∀ v ∈ W r, dist v 0 < d → N v ≤ B

include closed inv in
theorem noEscape (o : R) (N : E → ℝ)
    (step : ∀ (n : ℕ) (x : E) (r : R), W r ≤ W o → ∀ d : ℝ, 0 < d →
      ∃ (v : E) (t : R) (e : ℝ), v ∈ W r ∧ dist v 0 < d ∧ W t ≤ W r ∧ 0 < e ∧
        ∀ w ∈ W t, dist w 0 < e → (n:ℝ) < N (x+v+w)) : False := by
  let Tile := {s : E × R × ℝ // W s.2.1 ≤ W o ∧ 0 < s.2.2}
  let B : Tile → Set E := fun s =>
    {z | z-s.val.1 ∈ W s.val.2.1} ∩ Metric.closedBall s.val.1 s.val.2.2
  have center (s : Tile) : s.val.1 ∈ B s := by
    exact ⟨by simp, Metric.mem_closedBall.mpr (by simpa using s.property.2.le)⟩
  have cl (s : Tile) : IsClosed (B s) :=
    ((closed s.val.2.1).preimage (continuous_id.sub continuous_const)).inter
      Metric.isClosed_closedBall
  have refineTile : ∀ (n : ℕ) (s : Tile), ∃ t : Tile, B t ⊆ B s ∧
      t.val.2.2 ≤ 1*(1/2:ℝ)^n ∧ ∀ z ∈ B t, (n:ℝ) < N z := by
    intro n s
    obtain ⟨v,t,e,hv,hd,ht,he,above⟩ :=
      step n s.val.1 s.val.2.1 s.property.1 s.val.2.2 s.property.2
    let δ := min (1*(1/2:ℝ)^n) (min (e/2) (s.val.2.2 - dist v 0))
    have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by linarith))
    refine ⟨⟨(s.val.1+v,t,δ),ht.trans s.property.1,hδ⟩, ?_, min_le_left _ _, ?_⟩
    · intro z hz
      change z-(s.val.1+v) ∈ W t ∧ z ∈ Metric.closedBall (s.val.1+v) δ at hz
      constructor
      · have h := (W s.val.2.1).add_mem (ht hz.1) hv
        change z - s.val.1 ∈ W s.val.2.1
        simpa only [sub_add_eq_sub_sub, sub_add_cancel] using h
      · apply Metric.mem_closedBall.mpr
        have h := dist_triangle z (s.val.1+v) s.val.1
        rw [inv] at h
        have hi : δ ≤ s.val.2.2 - dist v 0 :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        linarith [Metric.mem_closedBall.mp hz.2]
    · intro z hz
      change z-(s.val.1+v) ∈ W t ∧ z ∈ Metric.closedBall (s.val.1+v) δ at hz
      have hi : δ ≤ e/2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hdist : dist (z-(s.val.1+v)) 0 < e := by
        rw [← inv (s.val.1+v), add_sub_cancel]
        linarith [Metric.mem_closedBall.mp hz.2]
      simpa using above _ hz.1 hdist
  choose nxt hn using refineTile
  let s : ℕ → Tile := Nat.rec (motive := fun _ => Tile) ⟨(0,o,1),le_rfl,one_pos⟩ nxt
  have hs (n : ℕ) : s (n+1) = nxt n (s n) := rfl
  have down : Antitone (fun n => B (s n)) := antitone_nat_of_succ_le
    (fun n => by change B (s (n+1)) ⊆ B (s n); rw [hs]; exact (hn n (s n)).1)
  let f : ℕ → E := fun n => (s (n+1)).val.1
  have hc : CauchySeq f := by
    refine cauchySeq_of_le_geometric (1/2:ℝ) 1 (by norm_num) ?_
    intro n
    have h : f (n+1) ∈ B (s (n+1)) := down (Nat.le_succ (n+1)) (center _)
    rw [dist_comm]
    exact (Metric.mem_closedBall.mp h.2).trans
      (show (s (n+1)).val.2.2 ≤ _ by rw [hs]; exact (hn n (s n)).2.1)
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨n,hgt⟩ := exists_nat_gt (N z)
  have mem : z ∈ B (s (n+1)) := by
    apply (cl _).mem_of_tendsto hz
    filter_upwards [eventually_ge_atTop n] with j hj
    exact down (Nat.succ_le_succ hj) (center _)
  rw [hs] at mem
  exact (not_lt_of_ge hgt.le) ((hn n (s n)).2.2 z mem)

/-- Two disjoint test subspaces and one cutoff. The first subspace is
where this cutoff is one, the second where it vanishes. -/
def compression (C : E → (E →+ ℝ)) (D : E → E → ℝ) : Prop :=
  ∀ u r, ∃ (i j : R) (M : ℝ), W i ≤ W r ∧ W j ≤ W r ∧ 0 ≤ M ∧
    ∀ x v, v ∈ W i → ∀ w ∈ W j,
      |C u v| ≤ M * (D u (x+v+w) + D u x)

omit [IsTopologicalAddGroup E] [CompleteSpace E] in
theorem large (r : R) (Y : E → ℝ) (h : ¬boundedNear W r Y)
    (d : ℝ) (hd : 0 < d) (M : ℝ) :
    ∃ v ∈ W r, dist v 0 < d ∧ M < Y v := by
  by_contra! hbad
  exact h ⟨d,hd,M,fun v hv hs => hbad v hv hs⟩

variable (C : E → (E →+ ℝ)) (D : E → E → ℝ) (cut : compression W C D)
include closed inv cut

/-- A single slot of the covariance has a bounded neighbourhood on some ball. -/
theorem oneSlot (o : R) (u : E) :
    ∃ r, W r ≤ W o ∧ boundedNear W r (fun y => |C u y|) := by
  by_contra! h
  apply noEscape W closed inv o (D u)
  intro n x r hr d hd
  obtain ⟨i,j,M,hi,hj,hM,gate⟩ := cut u r
  obtain ⟨v,hv,hs,hb⟩ := large W i _ (h i (hi.trans hr)) d hd
    (M * ((n:ℝ) + D u x))
  refine ⟨v,j,1,hi hv,hs,hj,one_pos,?_⟩
  intro w hw _
  by_contra! hle
  exact (not_le_of_gt hb) ((gate x v hv w hw).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hle _) hM))

/-- No homogeneity of the seminorm is needed beyond the diagonal and
Cauchy--Schwarz. Only the second slot of C is required to be additive. -/
theorem fieldBound (o : R) (Y : E → ℝ) (nn : ∀ x, 0 ≤ Y x)
    (diag : ∀ x, C x x = (Y x)^2)
    (cs : ∀ x y, |C x y| ≤ Y x * Y y) :
    ∃ r, W r ≤ W o ∧ boundedNear W r Y := by
  by_contra! h
  apply noEscape W closed inv o Y
  intro n x r hr d hd
  obtain ⟨v,hv,hs,hb⟩ := large W r Y (h r hr) d hd ((n:ℝ)+Y x+2)
  obtain ⟨t,ht,e,he,M,hM⟩ := oneSlot W closed inv C D cut r v
  obtain ⟨k,hk⟩ := exists_nat_gt (max M 1)
  have hmul : Continuous (fun y : E => k • y) := continuous_id.const_smul k
  have hn : ∀ᶠ w : E in 𝓝 0, dist (k • w) 0 < e := by
    have hcon : Tendsto (fun y : E => k • y) (𝓝 0) (𝓝 0) := by
      simpa using (hmul.tendsto (0:E))
    exact hcon.eventually (Metric.ball_mem_nhds 0 he)
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨v,t,δ,hv,hs,ht,hδ,?_⟩
  intro w hw hdw
  have hw1 := hM (k • w) ((W t).nsmul_mem hw k) (hsmall hdw)
  change |C v (k • w)| ≤ M at hw1
  rw [map_nsmul, nsmul_eq_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ k)] at hw1
  have hvw : |C v w| ≤ 1 := by
    have hm := lt_of_le_of_lt (le_max_left M 1) hk
    have hp := lt_of_le_of_lt (le_max_right M 1) hk
    by_contra! bad
    nlinarith
  have high := (le_abs_self _).trans (cs v (x+v+w))
  rw [map_add,map_add,diag] at high
  have low := (neg_le_abs _).trans (cs v x)
  have last := (neg_le_abs _).trans hvw
  have hpos : 1 < Y v := by linarith [nn x, Nat.cast_nonneg (α:=ℝ) n]
  by_contra! stop
  have t1 := mul_lt_mul_of_pos_left hb (lt_trans zero_lt_one hpos) 
  have t2 := mul_le_mul_of_nonneg_left stop (nn v)
  nlinarith

omit closed inv cut [IsTopologicalAddGroup E] [CompleteSpace E] [MetricSpace E] in
/-- Cutoff inequality from the two commutators, applied at the perturbed
and unperturbed tests. No continuity or growth assumption on D. -/
theorem fromCutoff
    (gate : ∀ u r, ∃ (i j : R) (A : E →+ E) (M : ℝ),
      W i ≤ W r ∧ W j ≤ W r ∧ 0 ≤ M ∧
      (∀ v ∈ W i, A v = v) ∧ (∀ w ∈ W j, A w = 0) ∧
      (∀ y, |C u (A y)| ≤ M * D u y)) :
    compression W C D := by
  intro u r
  obtain ⟨i,j,A,M,hi,hj,hM,fi,fj,b⟩ := gate u r
  refine ⟨i,j,M,hi,hj,hM,?_⟩
  intro x v hv w hw
  have h₁ := b (x+v+w)
  rw [map_add A, map_add A, fi v hv, fj w hw, add_zero, map_add] at h₁
  have h₂ := b x
  obtain ⟨h3,h4⟩ := abs_le.mp h₁
  obtain ⟨h5,h6⟩ := abs_le.mp h₂
  rw [abs_le]
  constructor <;> linarith

/-- Local continuity in the relative topology, from ordinary state
seminorm inequalities. The conclusion applies to either field. -/
theorem fieldContinuity (o : R) (Y : E → ℝ) (nn : ∀ x, 0 ≤ Y x)
    (diag : ∀ x, C x x = (Y x)^2)
    (cs : ∀ x y, |C x y| ≤ Y x * Y y)
    (scale : ∀ (k : ℕ) v, Y (k • v) = (k:ℝ) * Y v)
    (tri : ∀ x y, |Y x - Y y| ≤ Y (x-y)) :
    ∃ r, W r ≤ W o ∧ ContinuousOn Y (W r : Set E) := by
  obtain ⟨r,hr,e,he,M,hM⟩ := fieldBound W closed inv C D cut o Y nn diag cs
  refine ⟨r,hr,Metric.continuousOn_iff.mpr ?_⟩
  intro y hy ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (M / ε)
  have hbig : M < (k:ℝ) * ε := (div_lt_iff₀ hε).mp hk
  have hmul : Continuous (fun v : E => k • v) := continuous_id.const_smul k
  have lim : Tendsto (fun x : E => k • (x-y)) (𝓝 y) (𝓝 0) := by
    have hc : Continuous (fun x : E => k • (x-y)) := (continuous_id.sub continuous_const).const_smul k
    simpa using hc.tendsto y
  have ev : ∀ᶠ x in 𝓝 y, dist (k • (x-y)) 0 < e :=
    lim.eventually (Metric.ball_mem_nhds 0 he)
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨δ,hδ,?_⟩
  intro x hx hd
  have bounded := hM _ ((W r).nsmul_mem ((W r).sub_mem hx hy) k) (hh hd)
  rw [scale] at bounded
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (tri x y)
  by_contra! bad
  exact (not_le_of_gt hbig) ((mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg k)).trans bounded)

omit closed inv cut [IsTopologicalAddGroup E] [CompleteSpace E] [MetricSpace E] in
/-- Cauchy--Schwarz from positivity of real quadratic tests, including
the zero diagonal case. -/
theorem quadratic (a c b : ℝ) (hb : 0 ≤ b) (h : ∀ t : ℝ, 0 ≤ a + 2*t*c + t^2*b) :
    c^2 ≤ a*b := by
  by_cases hz : b = 0
  · subst b
    have he : c = 0 := by
      by_contra hn
      have hh := h (-(a+1)/(2*c))
      rw [mul_zero,add_zero] at hh
      have id : 2 * (-(a+1)/(2*c))*c = -(a+1) := by field_simp
      rw [id] at hh
      linarith
    simp [he]
  have hh := mul_nonneg (h (-c/b)) (sq_nonneg b)
  have id : (a+2*(-c/b)*c+(-c/b)^2*b)*b^2 = (a*b-c^2)*b := by
    field_simp
    ring
  rw [id] at hh
  have hp := lt_of_le_of_ne hb (Ne.symm hz)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh hp)

omit cut in
/-- The only numerical inequalities in this version are positivity of
the field combinations and of the cutoff/paired-product combinations.
D need not be continuous. It may be replaced by its absolute value. -/
theorem positivityToContinuity (o : R) (sym : ∀ x y, C x y = C y x)
    (pos : ∀ x y (t : ℝ), 0 ≤ C x x + 2*t*C x y + t^2*C y y)
    (gates : ∀ u r, ∃ (i j : R) (A : E →+ E) (a : ℝ),
      W i ≤ W r ∧ W j ≤ W r ∧ (∀ v ∈ W i, A v = v) ∧ (∀ w ∈ W j, A w = 0) ∧
      (∀ y (t : ℝ), 0 ≤ a^2 + 2*t*C u (A y) + t^2*(D u y)^2)) :
    ∃ r, W r ≤ W o ∧ ContinuousOn (fun v => Real.sqrt (C v v)) (W r : Set E) := by
  let Y := fun x => Real.sqrt (C x x)
  have nn : ∀ x, 0 ≤ Y x := fun _ => Real.sqrt_nonneg _
  have csq : ∀ x, 0 ≤ C x x := fun x => by simpa using pos x x 0
  have sq : ∀ x, (Y x)^2 = C x x := fun x => Real.sq_sqrt (csq x)
  have hyp : compression W C (fun x y => |D x y|) := by
    apply fromCutoff
    intro u r
    obtain ⟨i,j,A,a,hi,hj,l,h,g⟩ := gates u r
    refine ⟨i,j,A,|a|,hi,hj,abs_nonneg _,l,h,?_⟩
    intro y
    have bound := quadratic _ _ _ (sq_nonneg _) (g y)
    apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg a) (abs_nonneg _))
    rwa [sq_abs,mul_pow,sq_abs,sq_abs]
  have cs : ∀ x y, |C x y| ≤ Y x * Y y := by
    intro x y
    apply le_of_sq_le_sq _ (mul_nonneg (nn x) (nn y))
    rw [sq_abs,mul_pow,sq,sq]
    exact quadratic _ _ _ (csq y) (pos x y)
  refine fieldContinuity W closed inv C _ hyp o Y nn (fun x => (sq x).symm) cs ?_ ?_
  · intro k v
    have he : (Y (k • v))^2 = ((k:ℝ)*Y v)^2 := by
      rw [sq, map_nsmul, nsmul_eq_mul, sym (k • v) v, map_nsmul, nsmul_eq_mul, mul_pow, sq]
      ring
    exact (sq_eq_sq₀ (nn _) (mul_nonneg (Nat.cast_nonneg _) (nn _))).mp he
  · intro x y
    apply le_of_sq_le_sq _ (nn _)
    rw [sq_abs, sq, map_sub, sym (x-y) x, sym (x-y) y, map_sub, map_sub, sym y x]
    nlinarith [sq x, sq y, (le_abs_self _).trans (cs x y)]

end LocalContinuity
#print axioms LocalContinuity.noEscape
#print axioms LocalContinuity.large
#print axioms LocalContinuity.oneSlot
#print axioms LocalContinuity.fieldBound
#print axioms LocalContinuity.fromCutoff
#print axioms LocalContinuity.fieldContinuity
#print axioms LocalContinuity.quadratic
#print axioms LocalContinuity.positivityToContinuity
