import Nightfall.SymbolicRows
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

open scoped BigOperators
namespace Nightfall.Recoverability

variable {I J B : Type*} [Fintype I]

/-- A signed Laurent system on a fixed nonzero support. -/
def laurentRows {K : Type*} [Field K] (A : J → I → ℤ) (η : J → K) (x : I → K) : Prop :=
  ∀ j, ∏ i, x i ^ A j i = η j

def rowKernel {K : Type*} [Ring K] (A : J → I → ℤ) (v : I → K) : Prop :=
  ∀ j, ∑ i, A j i • v i = 0

noncomputable def realSign (x : ℝ) : ℚ := if x < 0 then -1 else 1

lemma realSign_values (x : ℝ) : realSign x = -1 ∨ realSign x = 1 := by
  by_cases h : x < 0 <;> simp [realSign,h]

lemma sign_abs_decomposition (x : ℝ) : (realSign x : ℝ) * |x| = x := by
  by_cases h : x < 0
  · simp [realSign,h,abs_of_neg h]
  · simp [realSign,h,abs_of_nonneg (le_of_not_gt h)]

/-- Signed equations separate into sign equations and homogeneous log rows. -/
theorem laurent_sign_and_kernel (A : J → I → ℤ) (η : J → ℚ) (x : I → ℝ)
    (hx : ∀ i, x i ≠ 0) (hη : ∀ j, η j = -1 ∨ η j = 1)
    (h : laurentRows A (fun j => (η j : ℝ)) x) :
    laurentRows A η (fun i => realSign (x i)) ∧
      rowKernel A (fun i => Real.log |x i|) := by
  classical
  constructor
  · intro j
    have habs : (∏ i, |x i| ^ A j i) = 1 := by
      have he := congrArg abs (h j)
      rw [Finset.abs_prod] at he
      simp only [abs_zpow] at he
      rcases hη j with hj | hj <;> simpa [hj] using he
    have he : (∏ i, (realSign (x i) : ℝ) ^ A j i) = (η j : ℝ) := by
      calc
        _ = (∏ i, (realSign (x i) : ℝ) ^ A j i) *
            (∏ i, |x i| ^ A j i) := by rw [habs,mul_one]
        _ = ∏ i, x i ^ A j i := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro i _
          rw [← mul_zpow,sign_abs_decomposition]
        _ = _ := h j
    exact_mod_cast he
  · intro j
    have he := congrArg Real.log (h j)
    rw [Real.log_prod (fun i _ => zpow_ne_zero _ (hx i))] at he
    simp only [Real.log_zpow] at he
    simp only [Real.log_abs,zsmul_eq_mul]
    rcases hη j with hj | hj <;> simpa [hj, Real.log_neg_eq_log] using he

/-- A rational linear functional separates a nonzero coordinate difference
    of a real solution to integer homogeneous rows. No rank/base-change
    theorem is needed. -/
theorem rational_kernel_separation (A : J → I → ℤ) (v : I → ℝ)
    (h : rowKernel A v) (p q : I) (hpq : v p ≠ v q) :
    ∃ b : I → ℚ, rowKernel A b ∧ b p ≠ b q := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ (sub_ne_zero.mpr hpq)
  refine ⟨fun i => f (v i),?_,?_⟩
  · intro j
    have he := congrArg f (h j)
    simpa only [map_sum,map_zsmul,map_zero] using he
  · intro he
    apply hf
    change f (v p) = f (v q) at he
    rw [map_sub,he,sub_self]

/-- Clear all denominators by a single nonzero integer, preserving both
    the kernel equations and inequality of two coordinates. -/
theorem clear_kernel_denominators (A : J → I → ℤ) (v : I → ℚ)
    (h : rowKernel A v) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ b : I → ℤ, rowKernel A b ∧
      ∀ i, (b i : ℚ) = (d : ℚ) * v i := by
  classical
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) v
  choose b hb using hd
  have hb' (i : I) : (b i : ℚ) = (d : ℤ) * v i := by
    simpa [IsLocalization.IsInteger,Algebra.smul_def] using hb i
  have hd' : ((d : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  refine ⟨(d : ℤ),by exact_mod_cast hd',b,?_,hb'⟩
  · intro j
    have he : (∑ i, (A j i : ℚ) * (b i : ℚ)) = 0 := by
      have heq : (∑ i, (A j i : ℚ) * (b i : ℚ)) =
          ∑ i, ((d : ℤ) : ℚ) * ((A j i : ℚ) * v i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hb' i]
        ring
      rw [heq,← Finset.mul_sum]
      have hh := h j
      simp only [zsmul_eq_mul] at hh
      rw [hh,mul_zero]
    have hi : (∑ i, A j i * b i) = 0 := by exact_mod_cast he
    simpa [zsmul_eq_mul] using hi

theorem integer_kernel_separation (A : J → I → ℤ) (v : I → ℚ)
    (h : rowKernel A v) (p q : I) (hpq : v p ≠ v q) :
    ∃ b : I → ℤ, rowKernel A b ∧ b p ≠ b q := by
  obtain ⟨d,hd,b,hb,he⟩ := clear_kernel_denominators A v h
  refine ⟨b,hb,?_⟩
  intro e
  have hex : (d : ℚ) * v p = (d : ℚ) * v q := by rw [← he p,← he q,e]
  exact hpq (mul_left_cancel₀ (by exact_mod_cast hd) hex)

/-- A base-two integer direction solving the homogeneous row system
    preserves the sign equations. -/
theorem signed_power_solution (A : J → I → ℤ) (η : J → ℚ) (s : I → ℚ)
    (b : I → ℤ) (hs : laurentRows A η s) (hb : rowKernel A b) :
    laurentRows A η (fun i => s i * (2:ℚ)^b i) := by
  classical
  intro j
  have hprod (u : Finset I) :
      (∏ i ∈ u, (2:ℚ) ^ (b i * A j i)) =
        (2:ℚ) ^ (∑ i ∈ u, b i * A j i) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i t hi ht =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ht,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
  calc
    _ = (∏ i, s i ^ A j i) * ∏ i, (2:ℚ) ^ (b i * A j i) := by
      simp_rw [mul_zpow,← zpow_mul]
      rw [Finset.prod_mul_distrib]
    _ = η j := by
      rw [hs j,hprod]
      have he : ∑ i, b i * A j i = 0 := by
        simpa [zsmul_eq_mul,mul_comm] using hb j
      rw [he,zpow_zero,mul_one]

/-- Every real nonzero-support Laurent solution distinguishing the two
    indicated coordinates has an exact, rational signed-power witness.
    The integer magnitude direction can be a separating kernel vector.
    This theorem has no rational-point oracle premise. -/
theorem rational_laurent_witness (A : J → I → ℤ) (η : J → ℚ)
    (x : I → ℝ) (hx : ∀ i, x i ≠ 0) (hη : ∀ j, η j = -1 ∨ η j = 1)
    (h : laurentRows A (fun j => (η j : ℝ)) x) (p q : I) (hpq : x p ≠ x q) :
    ∃ s : I → ℚ, ∃ b : I → ℤ,
      (∀ i, s i = -1 ∨ s i = 1) ∧ rowKernel A b ∧
      laurentRows A η (fun i => s i * (2:ℚ)^b i) ∧
      s p * (2:ℚ)^b p ≠ s q * (2:ℚ)^b q := by
  classical
  obtain ⟨hs,hker⟩ := laurent_sign_and_kernel A η x hx hη h
  let s := fun i => realSign (x i)
  have hsv : ∀ i, s i = -1 ∨ s i = 1 := fun i => realSign_values (x i)
  by_cases hsign : s p = s q
  · have hlogs : Real.log |x p| ≠ Real.log |x q| := by
      intro he
      have habs := Real.log_injOn_pos (abs_pos.mpr (hx p)) (abs_pos.mpr (hx q)) he
      apply hpq
      rw [← sign_abs_decomposition (x p),← sign_abs_decomposition (x q)]
      exact congrArg₂ (fun a : ℚ => fun b : ℝ => (a : ℝ)*b) hsign habs
    obtain ⟨r,hr,hrpq⟩ := rational_kernel_separation A _ hker p q hlogs
    obtain ⟨b,hb,hbpq⟩ := integer_kernel_separation A r hr p q hrpq
    refine ⟨s,b,hsv,hb,signed_power_solution A η s b hs hb,?_⟩
    intro e
    have hsp : s p ≠ 0 := by rcases hsv p with h | h <;> simp [h]
    rw [← hsign] at e
    exact hbpq (zpow_right_injective₀ (by norm_num : (0:ℚ)<2) (by norm_num)
      (mul_left_cancel₀ hsp e))
  · have hb : rowKernel A (fun _ => (0:ℤ)) := by intro j; simp
    refine ⟨s,fun _ => 0,hsv,hb,signed_power_solution A η s _ hs hb,?_⟩
    simpa using hsign


/-- Row-kernel as a rational vector subspace, so a finite basis is
    available irrespective of the number of equations. -/
def rationalRowSubmodule (A : J → I → ℤ) : Submodule ℚ (I → ℚ) where
  carrier := {v | rowKernel A v}
  zero_mem' := by
    intro j
    simp
  add_mem' := by
    intro x y hx hy j
    change rowKernel A x at hx
    change rowKernel A y at hy
    simp only [Pi.add_apply,zsmul_add,Finset.sum_add_distrib]
    rw [hx j,hy j,add_zero]
  smul_mem' := by
    intro c x hx j
    change rowKernel A x at hx
    simp only [Pi.smul_apply,smul_eq_mul,zsmul_eq_mul]
    have he : (∑ i, (A j i : ℚ) * (c * x i)) = c * ∑ i, (A j i : ℚ) * x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he]
    have hj := hx j
    simp only [zsmul_eq_mul] at hj
    rw [hj,mul_zero]

/-- A finite integer list spans the rational row kernel, obtained by clearing
    the denominators of a finite rational basis. The theorem is existential;
    a computed list from row reduction can use the same certificate. -/
theorem exists_integer_kernel_spanning_list (A : J → I → ℤ) :
    ∃ n : ℕ, ∃ b : Fin n → I → ℤ,
      (∀ k, rowKernel A (b k)) ∧
      ∀ v : I → ℚ, rowKernel A v → ∃ c : Fin n → ℚ,
        ∀ i, v i = ∑ k, c k * (b k i : ℚ) := by
  classical
  let S := rationalRowSubmodule A
  let n := Module.finrank ℚ S
  let B := Module.finBasis ℚ S
  have hker (k : Fin n) : rowKernel A (B k : I → ℚ) := (B k).property
  choose d hd b hb he using (fun k : Fin n => clear_kernel_denominators A (B k) (hker k))
  refine ⟨n,b,hb,?_⟩
  intro v hv
  let vv : S := ⟨v,hv⟩
  refine ⟨fun k => B.repr vv k / (d k : ℚ),?_⟩
  intro i
  have hsum := congrArg (fun w : S => w.val) (B.sum_repr vv)
  change (↑(∑ k, (B.repr vv k) • B k) : I → ℚ) = v at hsum
  rw [Submodule.coe_sum] at hsum
  simp only [Submodule.coe_smul] at hsum
  have hsum' : (∑ k, B.repr vv k * (B k : I → ℚ) i) = v i := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hsum i
  rw [← hsum']
  apply Finset.sum_congr rfl
  intro k _
  rw [he k i]
  have hn : (d k : ℚ) ≠ 0 := by exact_mod_cast hd k
  field_simp

def maskSign (s : I → Bool) (i : I) : ℚ := if s i then -1 else 1

/-- At most one integer direction per list entry, plus the zero direction.
    Every sign pattern is finite, and the span certificate suffices for
    completeness of the test. -/
def candidateDirection (b : B → I → ℤ) (o : Option B) : I → ℤ :=
  match o with
  | none => fun _ => 0
  | some k => b k

theorem finite_laurent_direction_test [Fintype B]
    (A : J → I → ℤ) (η : J → ℚ) (hη : ∀ j, η j = -1 ∨ η j = 1)
    (b : B → I → ℤ)
    (hb : ∀ k, rowKernel A (b k))
    (hspan : ∀ v : I → ℚ, rowKernel A v → ∃ c : B → ℚ,
      ∀ i, v i = ∑ k, c k * (b k i : ℚ)) (p q : I) :
    (∃ x : I → ℝ, (∀ i, x i ≠ 0) ∧
      laurentRows A (fun j => (η j : ℝ)) x ∧ x p ≠ x q) ↔
    ∃ s : I → Bool, ∃ o : Option B,
      laurentRows A η (fun i => maskSign s i * (2:ℚ)^candidateDirection b o i) ∧
      maskSign s p * (2:ℚ)^candidateDirection b o p ≠
        maskSign s q * (2:ℚ)^candidateDirection b o q := by
  classical
  constructor
  · rintro ⟨x,hx,hrows,hpq⟩
    obtain ⟨hs,hker⟩ := laurent_sign_and_kernel A η x hx hη hrows
    let s : I → Bool := fun i => decide (x i < 0)
    have hsign (i : I) : maskSign s i = realSign (x i) := by
      by_cases hi : x i < 0 <;> simp [maskSign,s,realSign,hi]
    have hsm : laurentRows A η (maskSign s) := by
      rw [show maskSign s = fun i => realSign (x i) from funext hsign]
      exact hs
    by_cases h : maskSign s p = maskSign s q
    · have hlogs : Real.log |x p| ≠ Real.log |x q| := by
        intro he
        have habs : |x p| = |x q| := Real.log_injOn_pos (abs_pos.mpr (hx p)) (abs_pos.mpr (hx q)) he
        apply hpq
        rw [← sign_abs_decomposition (x p),← sign_abs_decomposition (x q),← hsign p,← hsign q,h,habs]
      obtain ⟨v,hv,hneq⟩ := rational_kernel_separation A _ hker p q hlogs
      obtain ⟨c,hc⟩ := hspan v hv
      have hk : ∃ k, b k p ≠ b k q := by
        by_contra! hn
        apply hneq
        rw [hc p,hc q]
        simp [hn]
      obtain ⟨k,hk⟩ := hk
      refine ⟨s,some k,signed_power_solution A η _ _ hsm (hb k),?_⟩
      change maskSign s p * (2:ℚ)^b k p ≠ maskSign s q * (2:ℚ)^b k q
      intro he
      rw [← h] at he
      have hn : maskSign s p ≠ 0 := by cases e : s p <;> simp [maskSign,e]
      exact hk (zpow_right_injective₀ (by norm_num : (0:ℚ)<2) (by norm_num)
        (mul_left_cancel₀ hn he))
    · refine ⟨s,none,?_ ,?_⟩
      · have h0 : rowKernel A (fun _ => (0:ℤ)) := by intro j; simp
        exact signed_power_solution A η _ _ hsm h0
      · simpa [candidateDirection] using h
  · rintro ⟨s,o,hs,hneq⟩
    let x : I → ℚ := fun i => maskSign s i * (2:ℚ)^candidateDirection b o i
    refine ⟨fun i => (x i : ℝ),?_,?_,?_⟩
    · intro i
      have hsign : maskSign s i ≠ 0 := by cases e : s i <;> simp [maskSign,e]
      have hx : x i ≠ 0 := mul_ne_zero hsign (zpow_ne_zero _ (by norm_num))
      change (x i : ℝ) ≠ 0
      exact_mod_cast hx
    · intro j
      have he : ∏ i, x i ^ A j i = η j := hs j
      change (∏ i, (x i : ℝ) ^ A j i) = (η j : ℝ)
      exact_mod_cast he
    · have he : x p ≠ x q := hneq
      change (x p : ℝ) ≠ (x q : ℝ)
      exact_mod_cast he


/-- Removing a coordinate from the support kills a monomial exactly when
    its exponent on that coordinate is positive. -/
theorem monomial_ne_zero_iff {K X : Type*} [Field K] [Fintype X]
    (a : X → ℕ) (z : X → K) :
    (∏ i, z i ^ a i) ≠ 0 ↔ ∀ i, z i = 0 → a i = 0 := by
  classical
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h i hi
    by_contra hn
    exact h i (by simp [hi,hn])
  · intro h i
    by_cases hi : z i = 0
    · simp [h i hi]
    · exact pow_ne_zero _ hi

theorem same_support_monomials {K L X : Type*} [Field K] [Field L] [Fintype X]
    (a : X → ℕ) (z : X → K) (w : X → L)
    (h : ∀ i, z i = 0 ↔ w i = 0) :
    (∏ i, z i ^ a i) ≠ 0 ↔ (∏ i, w i ^ a i) ≠ 0 := by
  rw [monomial_ne_zero_iff,monomial_ne_zero_iff]
  exact ⟨fun he i hi => he i ((h i).mpr hi),fun he i hi => he i ((h i).mp hi)⟩

/-- A surviving monomial can be computed using just the nonzero support.
    No zero-coordinate division occurs. -/
theorem monomial_on_support {K X : Type*} [Field K] [Fintype X]
    (a : X → ℕ) (z : X → K) [DecidablePred fun i => z i ≠ 0]
    (h : (∏ i, z i ^ a i) ≠ 0) :
    (∏ i : {i : X // z i ≠ 0}, z i.val ^ a i.val) = ∏ i, z i ^ a i := by
  classical
  rw [← Finset.prod_subtype (Finset.univ.filter (fun i => z i ≠ 0))
    (fun i => by simp) (fun i => z i ^ a i)]
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro i _ hi
  have hz : z i = 0 := by simpa using hi
  simp [(monomial_ne_zero_iff a z).mp h i hz]

/-- For nonzero support variables, converting binomial equations to
    Laurent ratios and back is exact over any field. -/
theorem laurent_monomial_ratio {K X : Type*} [Field K] [Fintype X]
    (x : X → K) (hx : ∀ i, x i ≠ 0) (a b : X → ℕ) (e : K) :
    (∏ i, x i ^ ((a i : ℤ)-(b i : ℤ))) = e ↔
      (∏ i, x i ^ a i) = (∏ i, x i ^ b i) * e := by
  classical
  have hb : (∏ i, x i ^ b i) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ (hx i))
  simp_rw [zpow_sub₀ (hx _),zpow_natCast]
  rw [Finset.prod_div_distrib, div_eq_iff hb]
  rw [mul_comm e]


/-- Use the original support index even after changing fields. -/
theorem monomial_on_retained_support {K X : Type*} [Field K] [Fintype X]
    (a : X → ℕ) (w : X → K) (U : X → Prop) [DecidablePred U]
    (h : ∀ i, ¬ U i → a i = 0) :
    (∏ i : {i : X // U i}, w i.val ^ a i.val) = ∏ i, w i ^ a i := by
  classical
  rw [← Finset.prod_subtype (Finset.univ.filter U) (fun i => by simp)
    (fun i => w i ^ a i)]
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro i _ hi
  have hz : ¬ U i := by simpa using hi
  simp [h i hz]

/-- The same rational template interpreted over a possibly larger field. -/
def interpretedLabel {K D I : Type*} [Field K] [DecidableEq K] [Fintype D] [Fintype I]
    [DecidableEq I] (e : ℚ →+* K) (α : I → D ⊕ D → ℕ)
    (T : Finset ℚ) (L : PhaseTemplate I T) : Prop :=
  ∃ x y : D → K, x ≠ y ∧
    survivingSlots (monomialRows α (Sum.elim x y)) = L.1 ∧
    ∀ i : L.1, monomialRows α (Sum.elim x y) i =
      monomialRows α (Sum.elim x y) (L.2.1 i) * e (L.2.2 i : ℚ)

theorem interpretedLabel_map {K L D I : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    [Fintype D] [Fintype I] [DecidableEq I] (e : ℚ →+* K) (f : K →+* L)
    (α : I → D ⊕ D → ℕ) (T : Finset ℚ) (label : PhaseTemplate I T) :
    interpretedLabel e α T label → interpretedLabel (f.comp e) α T label := by
  classical
  rintro ⟨x,y,hne,hS,hrow⟩
  let X := fun d => f (x d)
  let Y := fun d => f (y d)
  have he (i : I) :
      monomialRows α (Sum.elim X Y) i = f (monomialRows α (Sum.elim x y) i) := by
    unfold monomialRows
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro d _
    cases d <;> simp [X,Y,map_pow]
  refine ⟨X,Y,?_,?_,?_⟩
  · intro h
    apply hne
    funext d
    exact f.injective (congrFun h d)
  · ext i
    rw [← hS]
    simp [survivingSlots,he,map_ne_zero_iff f f.injective]
  · intro i
    rw [he,he,hrow i,map_mul]
    rfl

/-- Full support-stratified rational-witness transfer for real templates.
    The real solution may contain zeros and its representative labels
    need not form a normalized partition. -/
theorem real_label_rational_witness {D I : Type*} [Fintype D] [Fintype I]
    [DecidableEq I] (α : I → D ⊕ D → ℕ) (T : Finset ℚ)
    (L : PhaseTemplate I T) (hT : ∀ t ∈ T, t = -1 ∨ t = 1) :
    interpretedLabel (Rat.castHom ℝ) α T L ↔ labelAdmissible α T L := by
  classical
  constructor
  · rintro ⟨x,y,hxy,hS,hrow⟩
    let z := Sum.elim x y
    let U := {d : D ⊕ D // z d ≠ 0}
    let A : L.1 → U → ℤ := fun i u => (α i u : ℤ) - (α (L.2.1 i) u : ℤ)
    let η : L.1 → ℚ := fun i => L.2.2 i
    have hη (i : L.1) := hT (L.2.2 i) (L.2.2 i).property
    have hx (u : U) : z u ≠ 0 := u.property
    have hactive (i : L.1) : monomialRows α z i ≠ 0 := by
      have hi : (i : I) ∈ L.1 := i.property
      have hj := (congrArg (fun S : Finset I => (i : I) ∈ S) hS).mpr hi
      exact (Finset.mem_filter.mp hj).2
    have hr (i : L.1) :
        (∏ u : U, z u ^ α i u) = monomialRows α z i :=
      monomial_on_support (α i) z (hactive i)
    have hLaurent : laurentRows A (fun i => (η i : ℝ)) (fun u : U => z u) := by
      intro i
      apply (laurent_monomial_ratio (fun u : U => z u) hx
        (fun u => α i u) (fun u => α (L.2.1 i) u) (η i : ℝ)).mpr
      rw [hr i,hr (L.2.1 i)]
      exact hrow i
    let extend (w : U → ℚ) (d : D ⊕ D) : ℚ :=
      if h : z d ≠ 0 then w ⟨d,h⟩ else 0
    have hd : ∃ d : D, x d ≠ y d := by
      by_contra! he
      exact hxy (funext he)
    obtain ⟨d,hd⟩ := hd
    have hfind : ∃ w : U → ℚ, (∀ u, w u ≠ 0) ∧ laurentRows A η w ∧
        extend w (Sum.inl d) ≠ extend w (Sum.inr d) := by
      by_cases hx0 : z (Sum.inl d) = 0
      · have hy0 : z (Sum.inr d) ≠ 0 := by
          intro he
          exact hd (hx0.trans he.symm)
        obtain ⟨hs,_⟩ := laurent_sign_and_kernel A η _ hx hη hLaurent
        let w : U → ℚ := fun u => realSign (z u)
        have hne (u : U) : w u ≠ 0 := by rcases realSign_values (z u) with h | h <;> simp [w,h]
        refine ⟨w,hne,hs,?_⟩
        simpa [extend,hx0,hy0] using (hne ⟨Sum.inr d,hy0⟩).symm
      · by_cases hy0 : z (Sum.inr d) = 0
        · obtain ⟨hs,_⟩ := laurent_sign_and_kernel A η _ hx hη hLaurent
          let w : U → ℚ := fun u => realSign (z u)
          have hne (u : U) : w u ≠ 0 := by rcases realSign_values (z u) with h | h <;> simp [w,h]
          refine ⟨w,hne,hs,?_⟩
          simpa [extend,hx0,hy0] using hne ⟨Sum.inl d,hx0⟩
        · let p : U := ⟨Sum.inl d,hx0⟩
          let q : U := ⟨Sum.inr d,hy0⟩
          obtain ⟨s,b,hsv,hb,hs,hn⟩ := rational_laurent_witness A η _ hx hη hLaurent p q hd
          let w := fun u => s u * (2:ℚ)^b u
          have hne (u : U) : w u ≠ 0 := by
            apply mul_ne_zero
            · rcases hsv u with h | h <;> simp [h]
            · exact zpow_ne_zero _ (by norm_num)
          refine ⟨w,hne,hs,?_⟩
          simpa [extend,hx0,hy0,p,q,w] using hn
    obtain ⟨w,hw,hwrow,hwd⟩ := hfind
    let X := fun d => extend w (Sum.inl d)
    let Y := fun d => extend w (Sum.inr d)
    have he : Sum.elim X Y = extend w := by
      funext t
      cases t <;> rfl
    have hzero (t : D ⊕ D) : z t = 0 ↔ extend w t = 0 := by
      by_cases ht : z t = 0 <;> simp [extend,ht,hw]
    have hret (i : L.1) : (∏ u : U, w u ^ α i u) =
        monomialRows α (extend w) i := by
      have hret0 : ∀ t, ¬ z t ≠ 0 → α i t = 0 := by
        intro t ht
        exact (monomial_ne_zero_iff (α i) z).mp (hactive i) t (by simpa using ht)
      have hr0 := monomial_on_retained_support (α i) (extend w) (fun t => z t ≠ 0) hret0
      have hrew (u : U) : extend w u.val = w u := by simp [extend,u.property]
      simp_rw [hrew] at hr0
      exact hr0
    refine ⟨X,Y,?_,?_,?_⟩
    · intro e
      exact hwd (congrFun e d)
    · rw [he,← hS]
      ext i
      simp only [survivingSlots,Finset.mem_filter,Finset.mem_univ,true_and]
      exact (same_support_monomials (α i) z (extend w) hzero).symm
    · intro i
      rw [he,← hret i,← hret (L.2.1 i)]
      exact (laurent_monomial_ratio w hw (fun u => α i u)
        (fun u => α (L.2.1 i) u) (η i)).mp (hwrow i)
  · intro he
    have h0 : interpretedLabel (RingHom.id ℚ) α T L := by
      obtain ⟨x,y,hxy,hS,hrow⟩ := he
      exact ⟨x,y,hxy,hS,by simpa using hrow⟩
    exact interpretedLabel_map (RingHom.id ℚ) (Rat.castHom ℝ) α T L h0


/-- Executable finite sign/direction test on a supplied integer spanning
    list. Only rational, integer and Boolean operations are used. -/
def checkLaurentDirection [Fintype J] [Fintype B] [DecidableEq I] [DecidableEq B]
    (A : J → I → ℤ) (η : J → ℚ) (b : B → I → ℤ) (p q : I) : Bool :=
  decide (∃ (s : I → Bool) (o : Option B),
    let x := fun i => maskSign s i * (2:ℚ)^candidateDirection b o i
    (∀ j : J, (∏ i, x i ^ A j i) = η j) ∧ x p ≠ x q)

theorem checkLaurentDirection_iff [Fintype J] [Fintype B] [DecidableEq I] [DecidableEq B]
    (A : J → I → ℤ) (η : J → ℚ) (hη : ∀ j, η j = -1 ∨ η j = 1)
    (b : B → I → ℤ) (hb : ∀ k, rowKernel A (b k))
    (hspan : ∀ v : I → ℚ, rowKernel A v → ∃ c : B → ℚ,
      ∀ i, v i = ∑ k, c k * (b k i : ℚ)) (p q : I) :
    checkLaurentDirection A η b p q = true ↔
      ∃ x : I → ℝ, (∀ i, x i ≠ 0) ∧
        laurentRows A (fun j => (η j : ℝ)) x ∧ x p ≠ x q := by
  classical
  rw [finite_laurent_direction_test A η hη b hb hspan p q]
  simp [checkLaurentDirection,laurentRows]

end Nightfall.Recoverability
