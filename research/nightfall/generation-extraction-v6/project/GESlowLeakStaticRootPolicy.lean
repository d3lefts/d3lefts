import GESlowLeakQuadraticRecenter
import GESlowLeakQuadraticBoxMargins
import GESlowLeakQuadraticRowBudget
import GESlowLeakRootGapQuadraticVariance
import GESlowLeakCenteredQuadraticSlope
import GESlowLeakStaticSubsetRead
import GESlowLeakStaticQuadraticThreshold
import GESlowLeakQuadraticSupportTail
import GESlowLeakKeptQuadratic
import GESlowLeakStaticQuadraticCharge

namespace Nightfall.GEv6.HeatBath
open Finset Nightfall.GEv6.QuadraticTransfer Nightfall.ProductSpace.RowBound
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

private theorem spin_abs_le_one (x : Bool) : |spin x|≤1 := by
  cases x <;> norm_num [spin]

private theorem source_mean_spin_bound (p : (I → Bool) → ℝ)
    (hp : ∀ x,0<p x) (hp1 : ∑ x,p x=1) (i : I) :
    |sourceMean p (fun x => spin (x i))|≤1 := by
  rw [abs_le]
  unfold sourceMean
  have ha (x : I → Bool) := abs_le.mp (spin_abs_le_one (x i))
  constructor
  · calc
      -1 = ∑ x,p x*(-1) := by rw [← Finset.sum_mul,hp1,one_mul]
      _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ha x).1 (hp x).le
  · calc
      _ ≤ ∑ x,p x*1 := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ha x).2 (hp x).le
      _ = 1 := by simp [hp1]

private theorem q_bilinear_eq_box (H : Matrix I I ℝ) (x y : I → ℝ) :
    qBilinear H x y=qbilin H x y := by
  unfold qBilinear qInner qbilin
  simp_rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem slope_on_original_section (m : I → ℝ) (H : Matrix I I ℝ)
    (hH0 : ∀ i,H i i=0) (i : I) (x : I → Bool) :
    qInner (H i) (centeredVector m (fill i (freeze i x) false)) =
      qInner (H i) (centeredVector m x) := by
  unfold qInner
  apply sum_congr rfl
  intro j _
  by_cases hj : j=i
  · subst j
    simp [hH0]
  · simp [centeredVector,fill,freeze,Function.update_of_ne hj]

private theorem static_fits_mono {t : ReadTree I Bool} {k n : ℕ}
    (hkn : k≤n) (hk : Fits k t) : Fits n t := by
  induction t generalizing k n with
  | stop => cases n <;> trivial
  | read i next ih =>
    cases k with
    | zero => exact False.elim hk
    | succ k =>
      cases n with
      | zero => omega
      | succ n =>
        exact fun a => ih a (Nat.le_of_succ_le_succ hkn) (hk a)

/-- A single original-law root gap implies a paid observation policy.
There is no conditioning step in the algorithm, and thus no assumption on
a gap of any posterior. -/
theorem root_gap_static_quadratic_observation
    (p : (I → Bool) → ℝ) (hp : ∀ x,0<p x) (hp1 : ∑ x,p x=1)
    (γ η : ℝ) (hg : 0<γ) (hg1 : γ≤1) (hη : 0<η)
    (hgap : RootHeatBathGap p γ) :
    ObservationCostAt p 2 η
      ⌈(4*((10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2))/(γ^2*η)⌉₊ := by
  classical
  intro f hunit hdegree
  obtain ⟨c,a,H,hS,hD,hf⟩ := degree_two_symmetric_zero_diagonal f hdegree
  let m := fun i => sourceMean p (fun x => spin (x i))
  let y := centeredVector m
  let A := fun i => a i+(∑ j,H i j*m j)
  let C := halfQuadratic c a H m
  have hcenter (x : I → Bool) : f x=halfQuadratic C A H (y x) := by
    rw [hf]
    have he : (fun i => boolSign (x i)) = fun i => y x i+m i := by
      funext i
      change spin (x i) = spin (x i)-m i+m i
      ring
    rw [he]
    exact half_quadratic_recenter c a H hS m (y x)
  have hbox (z : I → ℝ) (hz : ∀ i,z i=1 ∨ z i = -1) : |staticBoxQuad c a H z|≤1 := by
    let x : I → Bool := fun i => decide (z i=1)
    have hx : (fun i => boolSign (x i)) = z := by
      funext i
      rcases hz i with h|h <;> norm_num [x,boolSign,h]
    have hh := hf x
    rw [hx] at hh
    change f x=staticBoxQuad c a H z at hh
    rw [← hh,abs_of_nonneg (hunit x).1]
    exact (hunit x).2
  have hAb : (∑ i,|A i|)≤5*1 :=
    static_matrix_centering_l1 c a H hS hD 1 hbox m (source_mean_spin_bound p hp hp1)
  have hRb : (∑ i,rowSquareNorm H i)≤8*1 := by
    refine matrix_row_budget_of_signed_bound H 1 zero_le_one fun s t hs ht => ?_
    apply static_quadratic_bilinear_box c a H hS hD 1 hbox s t
    · intro i
      rcases hs i with h|h <;> simp [h]
    · intro i
      rcases ht i with h|h <;> simp [h]
  let w := fun i => |A i|+rowSquareNorm H i
  have hw0 (i : I) : 0≤w i := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hw : (∑ i,w i)≤13 := by
    change (∑ i,(|A i|+rowSquareNorm H i))≤13
    rw [Finset.sum_add_distrib]
    linarith
  obtain ⟨U,hU,hcut⟩ :=
    quadratic_static_threshold w 13 (γ^2*η/2) (by norm_num) (by positivity) hw0 hw
  let L := fun i => droppedLinear U A i
  let D := fun i j => droppedMatrix U H i j
  let K := fun x => keptQuadratic U C A H (y x)
  let r := fun x => f x-K x
  have hdS (i j : I) : D i j=D j i := by
    by_cases hi : i∈U <;> by_cases hj : j∈U <;> simp [D,droppedMatrix,hi,hj,hS i j]
  have hdD (i : I) : D i i=0 := by by_cases hi : i∈U <;> simp [D,droppedMatrix,hi,hD i]
  have hr (x : I → Bool) : r x=sourceQuadraticForm 0 L D m x := by
    change f x-keptQuadratic U C A H (y x)=_
    rw [hcenter x]
    have hh := kept_quadratic_remainder U C A H (y x)
    unfold halfQuadratic
    rw [hh]
    unfold sourceQuadraticForm
    simp only [zero_add]
    change _ = (∑ i,L i*y x i)+qBilinear D (y x) (y x)/2
    rw [q_bilinear_eq_box (D : Matrix I I ℝ) (y x) (y x)]
    simp only [L,D,droppedLinear,droppedMatrix]
  let row (i : I) (z : Frozen i) := L i+qInner (D i) (y (fill i z false))
  have ht (i : I) (z : Frozen i) : r (fill i z true)-r (fill i z false)=2*row i z := by
    rw [hr (fill i z true),hr (fill i z false)]
    have hh := source_quadratic_form_section_slope 0 L D hdS hdD m i (fill i z false)
    simpa only [freeze_fill,row,y] using hh
  have ht' (i : I) (x : I → Bool) :
      row i (freeze i x)=L i + sourceLinear p (D i) x := by
    have h := slope_on_original_section m D hdD i x
    unfold row
    change L i+qInner (D i) (centeredVector m (fill i (freeze i x) false)) =
      L i+qInner (D i) (centeredVector m x)
    rw [h]
  have hv := root_gap_quadratic_variance_of_slopes p hp hp1 γ hg hgap r L D row ht ht'
  let U1 := ∑ i ∈ univ \ U,(A i)^2
  let U2 := ∑ i ∈ univ \ U,∑ j,(H i j)^2
  have h12 : U1+U2≤γ^2*η/2 := by
    dsimp [U1,U2]
    rw [← Finset.sum_add_distrib]
    refine (sum_le_sum (fun i _ => ?_)).trans hcut
    have hs : (rowSquareNorm H i)^2=∑ j,(H i j)^2 :=
      Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg (H i j))
    rw [← hs]
    have hm : 0 ≤ |A i| * rowSquareNorm H i :=
      mul_nonneg (abs_nonneg (A i)) (Real.sqrt_nonneg _)
    change (A i)^2+(rowSquareNorm H i)^2 ≤ (|A i|+rowSquareNorm H i)^2
    rw [← sq_abs (A i)]
    nlinarith [hm]
  have hR : sourceVariance p r≤η := by
    refine quadratic_static_energy_budget _ (∑ i,(L i)^2) (∑ i,∑ j,(D i j)^2) U1 U2 γ η
      hg hg1 (sum_nonneg fun i _ => sq_nonneg (A i))
      (dropped_linear_energy U A).le (dropped_matrix_energy U H hS) h12 ?_
    apply hv.trans
    rw [Finset.sum_add_distrib,← Finset.sum_div] <;> exact le_rfl
  have hK (x x' : I → Bool) (h : ∀ i ∈ U,x i=x' i) : K x=K x' :=
    kept_quadratic_supported U C A H (y x) (y x') (fun i hi => by simp [y,centeredVector,h i hi])
  obtain ⟨q,hq,hcost⟩ := static_subset_centered_risk U p f K hK
  have hcharge : U.card≤⌈(4*((10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2))/(γ^2*η)⌉₊ := by
    refine hU.trans ?_
    simpa only [mul_one,one_pow] using quadratic_static_charge_le_product_scale 1 γ η hg hη
  have hc : treeLoss (fun i x => x i) f p q=sourceVariance p r := hcost
  exact ⟨q, static_fits_mono hcharge hq, hc.le.trans hR⟩

end
end Nightfall.GEv6.HeatBath
